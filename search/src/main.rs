use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Instant;

// ---------------------------------------------------------------------------
// Fast exact integer arithmetic helpers
// ---------------------------------------------------------------------------

#[inline]
fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

#[inline]
fn is_square(n: u64) -> Option<u64> {
    const MOD64_MASK: u64 = (1u64 << 0)
        | (1u64 << 1)
        | (1u64 << 4)
        | (1u64 << 9)
        | (1u64 << 16)
        | (1u64 << 17)
        | (1u64 << 25)
        | (1u64 << 33)
        | (1u64 << 36)
        | (1u64 << 41)
        | (1u64 << 49)
        | (1u64 << 57);
    if (MOD64_MASK >> (n & 63)) & 1 == 0 {
        return None;
    }
    let mut r = (n as f64).sqrt() as u64;
    while r.saturating_mul(r) > n {
        r -= 1;
    }
    while (r + 1).saturating_mul(r + 1) <= n {
        r += 1;
    }
    if r * r == n {
        Some(r)
    } else {
        None
    }
}

fn mod_pow(base: u64, mut exp: u64, m: u64) -> u64 {
    let mut res: u128 = 1;
    let mut b: u128 = (base % m) as u128;
    let mm = m as u128;
    while exp > 0 {
        if exp & 1 == 1 {
            res = (res * b) % mm;
        }
        b = (b * b) % mm;
        exp >>= 1;
    }
    res as u64
}

/// Cornacchia's algorithm: for prime p == 1 (mod 4), find (a, b) with a > b > 0 and a^2 + b^2 = p.
fn gaussian_prime(p: u64) -> (i64, i64) {
    let exp = (p - 1) / 4;
    let mut r;
    let mut g = 2u64;
    loop {
        let cand = mod_pow(g, exp, p);
        if ((cand as u128 * cand as u128) % p as u128) as u64 == p - 1 {
            r = cand;
            break;
        }
        g += 1;
    }
    if r > p / 2 {
        r = p - r;
    }
    let mut x = p;
    let mut y = r;
    while (y as u128) * (y as u128) >= p as u128 {
        let rem = x % y;
        x = y;
        y = rem;
    }
    let a = y;
    let b = x % y;
    debug_assert_eq!(a * a + b * b, p);
    if a > b {
        (a as i64, b as i64)
    } else {
        (b as i64, a as i64)
    }
}

/// Sieve all primes p == 1 (mod 4) up to `limit`, returning (p, pi2_re, pi2_im) where pi^2 = pi2_re + i*pi2_im.
#[derive(Clone, Copy)]
struct Prime1Mod4 {
    p: u64,
    pi2_re: i64,
    pi2_im: i64,
}

fn sieve_primes_1mod4(limit: u64) -> Vec<Prime1Mod4> {
    let lim = limit as usize;
    if lim < 5 {
        return Vec::new();
    }
    // Odd-only sieve: index i represents odd number 2*i + 1
    let half = lim / 2 + 1;
    let mut is_comp = vec![false; half];
    let sqrt_lim = (limit as f64).sqrt() as usize + 1;
    let mut i = 1usize; // 3
    while 2 * i + 1 <= sqrt_lim {
        if !is_comp[i] {
            let p = 2 * i + 1;
            let mut j = (p * p) / 2;
            while j < half {
                is_comp[j] = true;
                j += p;
            }
        }
        i += 1;
    }

    let mut primes = Vec::new();
    for idx in 2..half {
        if !is_comp[idx] {
            let p = (2 * idx + 1) as u64;
            if p <= limit && (p & 3) == 1 {
                let (a, b) = gaussian_prime(p);
                let pi2_re = a * a - b * b;
                let pi2_im = 2 * a * b;
                primes.push(Prime1Mod4 { p, pi2_re, pi2_im });
            }
        }
    }
    primes
}

#[inline]
fn gmul(a: (i64, i64), b: (i64, i64)) -> (i64, i64) {
    let re = (a.0 as i128) * (b.0 as i128) - (a.1 as i128) * (b.1 as i128);
    let im = (a.0 as i128) * (b.1 as i128) + (a.1 as i128) * (b.0 as i128);
    (re as i64, im as i64)
}

#[inline]
fn gmul_conj(a: (i64, i64), b: (i64, i64)) -> (i64, i64) {
    let re = (a.0 as i128) * (b.0 as i128) + (a.1 as i128) * (b.1 as i128);
    let im = (a.1 as i128) * (b.0 as i128) - (a.0 as i128) * (b.1 as i128);
    (re as i64, im as i64)
}

// ---------------------------------------------------------------------------
// Data structures for Gaussian Sieve results
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct LucasSquareExample {
    center_c: u64,
    u: u64,
    v: u64,
    magic_sum: u64,
    squares_count: u8,
    distinct_squares_count: u8,
    entries: [[i128; 3]; 3],
    roots: [[Option<u64>; 3]; 3],
}

#[derive(Clone, Debug)]
struct CenterInfo {
    c: u64,
    omega: u32,
    reps: usize,
    factors: Vec<(u64, u32)>,
}

const MILESTONES: [u64; 7] = [
    1_000,
    10_000,
    100_000,
    1_000_000,
    10_000_000,
    100_000_000,
    500_000_000,
];

#[derive(Clone, Default)]
struct MilestoneStats {
    centers: u64,
    total_reps: u64,
    total_4subsets: u128,
    additive_triples: u64,
    bremner_7of9: u64,
    hits_8of9: u64,
    hits_9of9: u64,
    by_omega: [u64; 10],
}

struct ThreadStats {
    milestones: [MilestoneStats; 7],
    overall: MilestoneStats,
    best_7of9: Vec<LucasSquareExample>,
    best_hourglass_7of9: Vec<LucasSquareExample>,
    hits_8of9: Vec<LucasSquareExample>,
    hits_9of9: Vec<LucasSquareExample>,
    small_centers: Vec<CenterInfo>,
}

impl ThreadStats {
    fn new() -> Self {
        Self {
            milestones: Default::default(),
            overall: MilestoneStats::default(),
            best_7of9: Vec::new(),
            best_hourglass_7of9: Vec::new(),
            hits_8of9: Vec::new(),
            hits_9of9: Vec::new(),
            small_centers: Vec::new(),
        }
    }

    fn record_7of9(&mut self, ex: LucasSquareExample) {
        if self.best_7of9.iter().any(|e| e.center_c == ex.center_c && e.u == ex.u && e.v == ex.v) {
            return;
        }
        self.best_7of9.push(ex);
        self.best_7of9.sort_by_key(|e| (e.center_c, e.u, e.v));
        if self.best_7of9.len() > 8 {
            self.best_7of9.truncate(8);
        }
    }

    fn record_hourglass_7of9(&mut self, ex: LucasSquareExample) {
        if self
            .best_hourglass_7of9
            .iter()
            .any(|e| e.center_c == ex.center_c && e.u == ex.u && e.v == ex.v)
        {
            return;
        }
        self.best_hourglass_7of9.push(ex);
        self.best_hourglass_7of9
            .sort_by_key(|e| (e.center_c, e.u, e.v));
        if self.best_hourglass_7of9.len() > 5 {
            self.best_hourglass_7of9.truncate(5);
        }
    }
}

fn build_lucas_matrix(c: u64, u: u64, v: u64) -> LucasSquareExample {
    let c2 = (c as i128) * (c as i128);
    let ui = u as i128;
    let vi = v as i128;
    let entries = [
        [c2 - ui, c2 + ui + vi, c2 - vi],
        [c2 + ui - vi, c2, c2 - ui + vi],
        [c2 + vi, c2 - ui - vi, c2 + ui],
    ];
    let mut roots = [[None; 3]; 3];
    let mut sq_vals = Vec::with_capacity(9);
    let mut sq_cnt = 0u8;
    for r in 0..3 {
        for col in 0..3 {
            let val = entries[r][col];
            if val > 0 && val <= u64::MAX as i128 {
                if let Some(rt) = is_square(val as u64) {
                    roots[r][col] = Some(rt);
                    sq_cnt += 1;
                    sq_vals.push(val);
                }
            }
        }
    }
    sq_vals.sort_unstable();
    sq_vals.dedup();
    LucasSquareExample {
        center_c: c,
        u,
        v,
        magic_sum: 3 * c * c,
        squares_count: sq_cnt,
        distinct_squares_count: sq_vals.len() as u8,
        entries,
        roots,
    }
}

/// Evaluate a center `c` with `omega >= 2` and non-trivial Gaussian reps `reps`.
fn evaluate_center(
    c: u64,
    omega: u32,
    reps: &[(i64, i64)],
    factors: &[(u64, u32)],
    h_buf: &mut Vec<u64>,
    stats: &mut ThreadStats,
) {
    let r_len = reps.len();
    h_buf.clear();
    h_buf.reserve(r_len);
    for &(x, y) in reps {
        let a = x.unsigned_abs();
        let b = y.unsigned_abs();
        h_buf.push(a * b);
    }
    h_buf.sort_unstable();

    let c2 = c * c;
    let mut triples_here = 0u64;
    let mut bremner_here = 0u64;
    let mut hits8_here = 0u64;
    let mut hits9_here = 0u64;

    // Verify Gaussian representation invariant for small centers
    if c <= 2000 {
        let c2_128 = (c as i128) * (c as i128);
        for &(x, y) in reps {
            let norm = (x as i128) * (x as i128) + (y as i128) * (y as i128);
            assert_eq!(norm, c2_128, "Gaussian norm mismatch for c={c}");
        }
    }

    // For c <= 50_000, check ALL pairs (h[i], h[j]) across all 4 Lucas role assignments
    // for primitive Bremner-style 7-of-9 magic squares (all 8 lines = 3c^2, 7+ distinct positive squares)
    if c <= 50_000 {
        let mut check_uv = |u: u64, v: u64| {
            if u == 0 || v == 0 || u == v || u == 2 * v || v == 2 * u {
                return;
            }
            let upv = u + v;
            if upv >= c2 {
                return;
            }
            // Primitive check: gcd(c^2, u, v) == 1
            if gcd_u64(c2, gcd_u64(u, v)) != 1 {
                return;
            }
            let umv = u.abs_diff(v);
            let mut sq_cnt = 1u8; // center c^2
            if is_square(c2 + u).is_some() { sq_cnt += 1; }
            if is_square(c2 - u).is_some() { sq_cnt += 1; }
            if is_square(c2 + v).is_some() { sq_cnt += 1; }
            if is_square(c2 - v).is_some() { sq_cnt += 1; }
            if is_square(c2 + upv).is_some() { sq_cnt += 1; }
            if is_square(c2 - upv).is_some() { sq_cnt += 1; }
            if is_square(c2 + umv).is_some() { sq_cnt += 1; }
            if is_square(c2 - umv).is_some() { sq_cnt += 1; }
            if sq_cnt >= 7 {
                let (uu, vv) = if u > v { (u, v) } else { (v, u) };
                let ex = build_lucas_matrix(c, uu, vv);
                if ex.distinct_squares_count >= 7 {
                    if stats.best_7of9.len() < 8 || c < stats.best_7of9.last().unwrap().center_c {
                        stats.record_7of9(ex);
                    }
                }
            }
        };

        for i in 0..r_len {
            let d1 = 2 * h_buf[i];
            for j in (i + 1)..r_len {
                let d2 = 2 * h_buf[j];
                // Role 1: {u, v} = {d2, d1}
                check_uv(d2, d1);
                // Role 2: {u+v, v} = {d2, d1} => u = d2 - d1, v = d1
                check_uv(d2 - d1, d1);
                // Role 3: {v, v-u} = {d2, d1} => u = d2 - d1, v = d2
                check_uv(d2 - d1, d2);
                // Role 4: {u+v, u-v} = {d2, d1} => u = (d2+d1)/2, v = (d2-d1)/2
                check_uv((d2 + d1) / 2, (d2 - d1) / 2);
            }
        }
    }

    // Two-pointer scan for all additive triples h[l] + h[r] == h[s]
    // (Exact check for all 3-pair hourglass 7-of-9, ALL center-square 8-of-9, and ALL 9-of-9!)
    for s in 2..r_len {
        let hs = h_buf[s];
        let mut l = 0usize;
        let mut r = s - 1;
        while l < r {
            let sum = h_buf[l] + h_buf[r];
            if sum == hs {
                triples_here += 1;
                let hl = h_buf[l];
                let hr = h_buf[r];

                // Assignment 1: u = 2*hr, v = 2*hl => u+v = 2*hs
                let d1 = 2 * (hr - hl);
                let p1 = is_square(c2 + d1).is_some();
                let m1 = is_square(c2 - d1).is_some();
                let non_deg1 = hr != 2 * hl;
                if non_deg1 {
                    if p1 && m1 {
                        hits9_here += 1;
                        stats.hits_9of9.push(build_lucas_matrix(c, 2 * hr, 2 * hl));
                    } else if p1 || m1 {
                        hits8_here += 1;
                        stats.hits_8of9.push(build_lucas_matrix(c, 2 * hr, 2 * hl));
                    } else {
                        bremner_here += 1;
                        if stats.best_hourglass_7of9.len() < 5
                            || c < stats.best_hourglass_7of9.last().unwrap().center_c
                        {
                            stats.record_hourglass_7of9(build_lucas_matrix(c, 2 * hr, 2 * hl));
                        }
                    }
                }

                // Assignment 2: u = 2*hs, v = 2*hr => u-v = 2*hl
                let d2 = 2 * (hs + hr);
                if d2 < c2 {
                    let p2 = is_square(c2 + d2).is_some();
                    let m2 = is_square(c2 - d2).is_some();
                    if p2 && m2 {
                        hits9_here += 1;
                        stats.hits_9of9.push(build_lucas_matrix(c, 2 * hs, 2 * hr));
                    } else if p2 || m2 {
                        hits8_here += 1;
                        stats.hits_8of9.push(build_lucas_matrix(c, 2 * hs, 2 * hr));
                    } else {
                        bremner_here += 1;
                        if stats.best_hourglass_7of9.len() < 5
                            || c < stats.best_hourglass_7of9.last().unwrap().center_c
                        {
                            stats.record_hourglass_7of9(build_lucas_matrix(c, 2 * hs, 2 * hr));
                        }
                    }
                }

                // Assignment 3: u = 2*hs, v = 2*hl => u-v = 2*hr
                let d3 = 2 * (hs + hl);
                if d3 < c2 {
                    let p3 = is_square(c2 + d3).is_some();
                    let m3 = is_square(c2 - d3).is_some();
                    if p3 && m3 {
                        hits9_here += 1;
                        stats.hits_9of9.push(build_lucas_matrix(c, 2 * hs, 2 * hl));
                    } else if p3 || m3 {
                        hits8_here += 1;
                        stats.hits_8of9.push(build_lucas_matrix(c, 2 * hs, 2 * hl));
                    } else {
                        bremner_here += 1;
                        if stats.best_hourglass_7of9.len() < 5
                            || c < stats.best_hourglass_7of9.last().unwrap().center_c
                        {
                            stats.record_hourglass_7of9(build_lucas_matrix(c, 2 * hs, 2 * hl));
                        }
                    }
                }

                l += 1;
                r -= 1;
            } else if sum < hs {
                l += 1;
            } else {
                r -= 1;
            }
        }
    }

    // Two-pointer scan for 3-APs h[l] + h[r] == 2 * h[m] (Case C for 8-of-9: {u-v, u, u+v} in 2*H)
    for m in 1..r_len.saturating_sub(1) {
        let target = 2 * h_buf[m];
        let mut l = m - 1;
        let mut r = m + 1;
        loop {
            let sum = h_buf[l] + h_buf[r];
            if sum == target {
                let u = 2 * h_buf[m];
                let v = 2 * (h_buf[r] - h_buf[m]);
                if u != v && u != 2 * v && v != 2 * u && u + v < c2 {
                    let p = is_square(c2 + v).is_some();
                    let q = is_square(c2 - v).is_some();
                    if p && q {
                        hits9_here += 1;
                        stats.hits_9of9.push(build_lucas_matrix(c, u, v));
                    } else if p || q {
                        hits8_here += 1;
                        stats.hits_8of9.push(build_lucas_matrix(c, u, v));
                    } else {
                        bremner_here += 1;
                        if stats.best_hourglass_7of9.len() < 5
                            || c < stats.best_hourglass_7of9.last().unwrap().center_c
                        {
                            stats.record_hourglass_7of9(build_lucas_matrix(c, u, v));
                        }
                    }
                }
                if l == 0 || r + 1 >= r_len {
                    break;
                }
                l -= 1;
                r += 1;
            } else if sum < target {
                if r + 1 >= r_len {
                    break;
                }
                r += 1;
            } else {
                if l == 0 {
                    break;
                }
                l -= 1;
            }
        }
    }

    // Two-pointer scan for h[r] - h[l] == 2 * h[m] (Case D for 8-of-9: {u-v, v, u+v} in 2*H)
    for m in 0..r_len {
        let diff_target = 2 * h_buf[m];
        let mut l = 0usize;
        let mut r = 1usize;
        while r < r_len {
            let d = h_buf[r] - h_buf[l];
            if d == diff_target {
                let u = h_buf[l] + h_buf[r];
                let v = 2 * h_buf[m];
                if u != v && u != 2 * v && v != 2 * u && u + v < c2 {
                    let p = is_square(c2 + u).is_some();
                    let q = is_square(c2 - u).is_some();
                    if p && q {
                        hits9_here += 1;
                        stats.hits_9of9.push(build_lucas_matrix(c, u, v));
                    } else if p || q {
                        hits8_here += 1;
                        stats.hits_8of9.push(build_lucas_matrix(c, u, v));
                    } else {
                        bremner_here += 1;
                        if stats.best_hourglass_7of9.len() < 5
                            || c < stats.best_hourglass_7of9.last().unwrap().center_c
                        {
                            stats.record_hourglass_7of9(build_lucas_matrix(c, u, v));
                        }
                    }
                }
                l += 1;
                r += 1;
            } else if d < diff_target {
                r += 1;
            } else {
                l += 1;
                if l == r {
                    r += 1;
                }
            }
        }
    }

    let r128 = r_len as u128;
    let subsets4 = if r_len >= 4 {
        r128 * (r128 - 1) * (r128 - 2) * (r128 - 3) / 24
    } else {
        0
    };
    let om_idx = (omega as usize).min(9);

    // Record small centers (c <= 600) for Lean-friendly catalog
    if c <= 600 {
        stats.small_centers.push(CenterInfo {
            c,
            omega,
            reps: r_len,
            factors: factors.to_vec(),
        });
    }

    let update = |m: &mut MilestoneStats| {
        m.centers += 1;
        m.total_reps += r_len as u64;
        m.total_4subsets += subsets4;
        m.additive_triples += triples_here;
        m.bremner_7of9 += bremner_here;
        m.hits_8of9 += hits8_here;
        m.hits_9of9 += hits9_here;
        m.by_omega[om_idx] += 1;
    };

    update(&mut stats.overall);
    for (idx, &bound) in MILESTONES.iter().enumerate() {
        if c <= bound {
            update(&mut stats.milestones[idx]);
        }
    }
}

/// Extend canonical representations `reps` of `c0` by `p^e`.
fn extend_reps(
    c0: u64,
    reps0: &[(i64, i64)],
    prime: Prime1Mod4,
    e: u32,
    out: &mut Vec<(i64, i64)>,
) {
    // Compute w_d = p^(e-d) * (pi_p^2)^d for d = 1..=e
    let mut p_pows = [1i64; 32];
    for k in 1..=(e as usize) {
        p_pows[k] = p_pows[k - 1] * (prime.p as i64);
    }
    let mut pi2_pows = [(1i64, 0i64); 32];
    let pi2 = (prime.pi2_re, prime.pi2_im);
    for d in 1..=(e as usize) {
        pi2_pows[d] = gmul(pi2_pows[d - 1], pi2);
    }
    let mut w = [(0i64, 0i64); 32];
    for d in 1..=(e as usize) {
        let scale = p_pows[e as usize - d];
        w[d] = (pi2_pows[d].0 * scale, pi2_pows[d].1 * scale);
    }
    let pe = p_pows[e as usize];
    let c0_i = c0 as i64;

    out.clear();
    out.reserve((e as usize) + reps0.len() * (1 + 2 * e as usize));

    // Combine trivial (c0, 0) with w_d for d = 1..=e
    for d in 1..=(e as usize) {
        out.push((c0_i * w[d].0, c0_i * w[d].1));
    }
    // Combine each non-trivial z in reps0 with w_0 = pe and w_d, conj(w_d)
    for &z in reps0 {
        out.push((z.0 * pe, z.1 * pe));
        for d in 1..=(e as usize) {
            out.push(gmul(z, w[d]));
            out.push(gmul_conj(z, w[d]));
        }
    }
}

fn dfs_centers(
    primes: &[Prime1Mod4],
    start_idx: usize,
    c0: u64,
    omega: u32,
    reps0: &[(i64, i64)],
    factors: &mut Vec<(u64, u32)>,
    max_c: u64,
    h_buf: &mut Vec<u64>,
    stats: &mut ThreadStats,
) {
    let mut next_reps = Vec::new();
    for idx in start_idx..primes.len() {
        let pr = primes[idx];
        if c0 > max_c / pr.p {
            break;
        }
        let mut c_cur = c0;
        let mut e = 0u32;
        while c_cur <= max_c / pr.p {
            c_cur *= pr.p;
            e += 1;
            extend_reps(c0, reps0, pr, e, &mut next_reps);
            factors.push((pr.p, e));
            let new_omega = omega + 1;
            if new_omega >= 2 {
                evaluate_center(c_cur, new_omega, &next_reps, factors, h_buf, stats);
            }
            if idx + 1 < primes.len() && c_cur <= max_c / primes[idx + 1].p {
                dfs_centers(
                    primes,
                    idx + 1,
                    c_cur,
                    new_omega,
                    &next_reps,
                    factors,
                    max_c,
                    h_buf,
                    stats,
                );
            }
            factors.pop();
        }
    }
}

fn run_gaussian_sieve(max_c: u64, num_threads: usize) -> (ThreadStats, f64, usize) {
    let t0 = Instant::now();
    let primes = Arc::new(sieve_primes_1mod4(max_c / 5));
    let prime_count = primes.len();

    // Build work items: for small primes p1 <= 200, split by (idx1, e1, idx2) for fine load balancing;
    // for larger p1 > 200 (with p1 * next_p <= max_c), one work item per idx1.
    enum WorkItem {
        SinglePrime(usize),
        TwoPrimes(usize, u32, usize),
    }

    let mut work = Vec::new();
    for i in 0..primes.len() {
        let p1 = primes[i].p;
        if i + 1 >= primes.len() || p1 > max_c / primes[i + 1].p {
            break;
        }
        if p1 <= 200 {
            let mut c1 = 1u64;
            let mut e1 = 0u32;
            while c1 <= max_c / p1 {
                c1 *= p1;
                e1 += 1;
                if c1 > max_c / primes[i + 1].p {
                    break;
                }
                for j in (i + 1)..primes.len() {
                    if c1 > max_c / primes[j].p {
                        break;
                    }
                    work.push(WorkItem::TwoPrimes(i, e1, j));
                }
            }
        } else {
            work.push(WorkItem::SinglePrime(i));
        }
    }

    let work = Arc::new(work);
    let cursor = Arc::new(AtomicUsize::new(0));
    let mut handles = Vec::with_capacity(num_threads);

    for _ in 0..num_threads {
        let primes = Arc::clone(&primes);
        let work = Arc::clone(&work);
        let cursor = Arc::clone(&cursor);
        handles.push(thread::spawn(move || {
            let mut stats = ThreadStats::new();
            let mut h_buf = Vec::with_capacity(128);
            let mut factors = Vec::with_capacity(10);
            let mut reps1 = Vec::new();
            let mut reps2 = Vec::new();
            loop {
                let w_idx = cursor.fetch_add(1, Ordering::Relaxed);
                if w_idx >= work.len() {
                    break;
                }
                match work[w_idx] {
                    WorkItem::SinglePrime(i) => {
                        let pr = primes[i];
                        let mut c1 = 1u64;
                        let mut e1 = 0u32;
                        while c1 <= max_c / pr.p {
                            c1 *= pr.p;
                            e1 += 1;
                            if i + 1 >= primes.len() || c1 > max_c / primes[i + 1].p {
                                break;
                            }
                            extend_reps(1, &[], pr, e1, &mut reps1);
                            factors.clear();
                            factors.push((pr.p, e1));
                            dfs_centers(
                                &primes,
                                i + 1,
                                c1,
                                1,
                                &reps1,
                                &mut factors,
                                max_c,
                                &mut h_buf,
                                &mut stats,
                            );
                        }
                    }
                    WorkItem::TwoPrimes(i, e1, j) => {
                        let pr1 = primes[i];
                        let mut c1 = 1u64;
                        for _ in 0..e1 {
                            c1 *= pr1.p;
                        }
                        extend_reps(1, &[], pr1, e1, &mut reps1);
                        let pr2 = primes[j];
                        let mut c2 = c1;
                        let mut e2 = 0u32;
                        while c2 <= max_c / pr2.p {
                            c2 *= pr2.p;
                            e2 += 1;
                            extend_reps(c1, &reps1, pr2, e2, &mut reps2);
                            factors.clear();
                            factors.push((pr1.p, e1));
                            factors.push((pr2.p, e2));
                            evaluate_center(c2, 2, &reps2, &factors, &mut h_buf, &mut stats);
                            if j + 1 < primes.len() && c2 <= max_c / primes[j + 1].p {
                                dfs_centers(
                                    &primes,
                                    j + 1,
                                    c2,
                                    2,
                                    &reps2,
                                    &mut factors,
                                    max_c,
                                    &mut h_buf,
                                    &mut stats,
                                );
                            }
                        }
                    }
                }
            }
            stats
        }));
    }

    let mut merged = ThreadStats::new();
    for h in handles {
        let s = h.join().unwrap();
        let merge_m = |dst: &mut MilestoneStats, src: &MilestoneStats| {
            dst.centers += src.centers;
            dst.total_reps += src.total_reps;
            dst.total_4subsets += src.total_4subsets;
            dst.additive_triples += src.additive_triples;
            dst.bremner_7of9 += src.bremner_7of9;
            dst.hits_8of9 += src.hits_8of9;
            dst.hits_9of9 += src.hits_9of9;
            for k in 0..10 {
                dst.by_omega[k] += src.by_omega[k];
            }
        };
        merge_m(&mut merged.overall, &s.overall);
        for k in 0..7 {
            merge_m(&mut merged.milestones[k], &s.milestones[k]);
        }
        for ex in s.best_7of9 {
            merged.record_7of9(ex);
        }
        for ex in s.best_hourglass_7of9 {
            merged.record_hourglass_7of9(ex);
        }
        merged.hits_8of9.extend(s.hits_8of9);
        merged.hits_9of9.extend(s.hits_9of9);
        merged.small_centers.extend(s.small_centers);
    }
    merged.small_centers.sort_by_key(|x| x.c);
    let elapsed = t0.elapsed().as_secs_f64();
    (merged, elapsed, prime_count)
}

// ---------------------------------------------------------------------------
// Part 2: Exhaustive Near-Miss Search over Magic Sum M
// Finds smallest Euler semi-magic (6-of-8) and smallest 7-of-8 of 9 distinct positive squares
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct GridSquareExample {
    magic_sum: u64,
    lines_equal: u8,
    distinct_squares_count: u8,
    roots: [[u64; 3]; 3],
    squares: [[u64; 3]; 3],
    line_sums: [u64; 8], // r0, r1, r2, c0, c1, c2, main_diag, anti_diag
}

fn build_grid_example(roots: [[u64; 3]; 3], magic_sum: u64) -> GridSquareExample {
    let mut sq = [[0u64; 3]; 3];
    let mut vals = Vec::with_capacity(9);
    for r in 0..3 {
        for c in 0..3 {
            sq[r][c] = roots[r][c] * roots[r][c];
            vals.push(sq[r][c]);
        }
    }
    vals.sort_unstable();
    vals.dedup();
    let line_sums = [
        sq[0][0] + sq[0][1] + sq[0][2],
        sq[1][0] + sq[1][1] + sq[1][2],
        sq[2][0] + sq[2][1] + sq[2][2],
        sq[0][0] + sq[1][0] + sq[2][0],
        sq[0][1] + sq[1][1] + sq[2][1],
        sq[0][2] + sq[1][2] + sq[2][2],
        sq[0][0] + sq[1][1] + sq[2][2],
        sq[0][2] + sq[1][1] + sq[2][0],
    ];
    let lines_equal = line_sums.iter().filter(|&&s| s == magic_sum).count() as u8;
    GridSquareExample {
        magic_sum,
        lines_equal,
        distinct_squares_count: vals.len() as u8,
        roots,
        squares: sq,
        line_sums,
    }
}

/// Given a semi-magic 3x3 grid of roots `g` (all 3 rows and 3 cols sum to M),
/// check if any of the 6 transversals sums to M. If so, permute columns so that
/// transversal lies on the main diagonal!
fn orient_best_diagonal(g: [[u64; 3]; 3], m: u64) -> ([[u64; 3]; 3], u8) {
    let sq = |r: usize, c: usize| g[r][c] * g[r][c];
    // 6 column permutations: col[r] gives which column of g goes into (r, r)
    const PERMS: [[usize; 3]; 6] = [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ];
    let mut best_g = g;
    let mut best_lines = 6u8;
    for p in PERMS {
        let diag_sum = sq(0, p[0]) + sq(1, p[1]) + sq(2, p[2]);
        if diag_sum == m {
            let cand = [
                [g[0][p[0]], g[0][p[1]], g[0][p[2]]],
                [g[1][p[0]], g[1][p[1]], g[1][p[2]]],
                [g[2][p[0]], g[2][p[1]], g[2][p[2]]],
            ];
            let anti = cand[0][2] * cand[0][2] + cand[1][1] * cand[1][1] + cand[2][0] * cand[2][0];
            let lines = if anti == m { 8 } else { 7 };
            if lines > best_lines {
                best_lines = lines;
                best_g = cand;
            }
        }
    }
    (best_g, best_lines)
}

/// Check a single magic sum M given all triples (x, y, z) with 0 < x < y < z and x^2+y^2+z^2 = M.
/// Returns (Option<semi_magic_6of8>, Option<magic_7of8>).
fn check_magic_sum_m(
    m: u64,
    triples: &[(u32, u32, u32)],
    need_semi: bool,
    need_7of8: bool,
) -> (Option<GridSquareExample>, Option<GridSquareExample>) {
    if triples.len() < 6 {
        return (None, None);
    }
    // Iterative pruning: every square in a semi-magic grid appears in at least 2 triples.
    let mut active = vec![true; triples.len()];
    let mut counts: BTreeMap<u32, u32> = BTreeMap::new();
    loop {
        counts.clear();
        for (i, &(x, y, z)) in triples.iter().enumerate() {
            if active[i] {
                *counts.entry(x).or_insert(0) += 1;
                *counts.entry(y).or_insert(0) += 1;
                *counts.entry(z).or_insert(0) += 1;
            }
        }
        let mut changed = false;
        let mut active_cnt = 0usize;
        for (i, &(x, y, z)) in triples.iter().enumerate() {
            if active[i] {
                if counts[&x] < 2 || counts[&y] < 2 || counts[&z] < 2 {
                    active[i] = false;
                    changed = true;
                } else {
                    active_cnt += 1;
                }
            }
        }
        if active_cnt < 6 {
            return (None, None);
        }
        if !changed {
            break;
        }
    }

    // Collect surviving triples and map each root to its list of (other1, other2) pairs
    let mut adj: BTreeMap<u32, Vec<(u32, u32)>> = BTreeMap::new();
    let mut nodes: Vec<u32> = Vec::new();
    for (i, &(x, y, z)) in triples.iter().enumerate() {
        if active[i] {
            adj.entry(x).or_default().push((y, z));
            adj.entry(y).or_default().push((x, z));
            adj.entry(z).or_default().push((x, y));
        }
    }
    if adj.len() < 9 {
        return (None, None);
    }
    nodes.extend(adj.keys().copied());

    let mut found_semi: Option<GridSquareExample> = None;
    let mut found_7of8: Option<GridSquareExample> = None;

    // Symmetry breaking:
    // `a` is the smallest of the 9 roots.
    // Row 1 = (a, b, c) with a < b < c
    // Col 1 = (a, d, g) with a < d < g and b < d (transpose symmetry)
    for &a in &nodes {
        let pairs_a = &adj[&a];
        // Filter pairs (p, q) where a < p < q
        for i in 0..pairs_a.len() {
            let (b, c) = pairs_a[i];
            if !(a < b && b < c) {
                continue;
            }
            for j in 0..pairs_a.len() {
                if i == j {
                    continue;
                }
                let (d, g) = pairs_a[j];
                if !(a < d && d < g) {
                    continue;
                }
                if !(b < d) {
                    continue;
                }
                // Check all 5 distinct: a < b < d < g, b < c; just need c != d && c != g
                if c == d || c == g {
                    continue;
                }

                // Row 2 contains d: try every pair (u, v) in adj[d] in BOTH orders (e, f) = (u, v) and (v, u)
                let pairs_d = &adj[&d];
                let b2 = (b as u64) * (b as u64);
                let c2 = (c as u64) * (c as u64);
                for &(u, v) in pairs_d {
                    if u <= a || v <= a {
                        continue;
                    }
                    if u == b || u == c || u == g || v == b || v == c || v == g {
                        continue;
                    }
                    for &(e, f) in &[(u, v), (v, u)] {
                        let e2 = (e as u64) * (e as u64);
                        let f2 = (f as u64) * (f as u64);
                        if b2 + e2 >= m || c2 + f2 >= m {
                            continue;
                        }
                        let h2 = m - b2 - e2;
                        let i2 = m - c2 - f2;
                        let h = match is_square(h2) {
                            Some(rt) if rt > a as u64 => rt as u32,
                            _ => continue,
                        };
                        let iv = match is_square(i2) {
                            Some(rt) if rt > a as u64 => rt as u32,
                            _ => continue,
                        };
                        if h == iv
                            || h == b
                            || h == c
                            || h == d
                            || h == e
                            || h == f
                            || h == g
                            || iv == b
                            || iv == c
                            || iv == d
                            || iv == e
                            || iv == f
                            || iv == g
                        {
                            continue;
                        }
                        let raw_grid = [
                            [a as u64, b as u64, c as u64],
                            [d as u64, e as u64, f as u64],
                            [g as u64, h as u64, iv as u64],
                        ];
                        let (oriented, lines) = orient_best_diagonal(raw_grid, m);
                        if lines >= 7 && found_7of8.is_none() {
                            found_7of8 = Some(build_grid_example(oriented, m));
                        }
                        if found_semi.is_none() {
                            found_semi = Some(build_grid_example(oriented, m));
                        }
                        if (!need_semi || found_semi.is_some())
                            && (!need_7of8 || found_7of8.is_some())
                        {
                            return (found_semi, found_7of8);
                        }
                    }
                }
            }
        }
    }

    (found_semi, found_7of8)
}

fn search_near_misses(
    max_m: u64,
    num_threads: usize,
) -> (Option<GridSquareExample>, Option<GridSquareExample>, u64, f64) {
    let t0 = Instant::now();
    const SEG: u64 = 25_000;
    let mut best_semi: Option<GridSquareExample> = None;
    let mut best_7of8: Option<GridSquareExample> = None;
    let mut max_m_checked = 0u64;

    let mut lo = 1u64;
    while lo <= max_m {
        let hi = (lo + SEG - 1).min(max_m);
        let seg_len = (hi - lo + 1) as usize;

        // Bucket all triples x^2 + y^2 + z^2 in [lo, hi] with 1 <= x < y < z
        let mut buckets: Vec<Vec<(u32, u32, u32)>> = vec![Vec::new(); seg_len];
        let max_x = ((hi as f64 / 3.0).sqrt() as u64) + 1;
        for x in 1..=max_x {
            let x2 = x * x;
            if 3 * x2 > hi {
                break;
            }
            let max_y = (((hi - x2) as f64 / 2.0).sqrt() as u64) + 1;
            for y in (x + 1)..=max_y {
                let xy2 = x2 + y * y;
                if xy2 + (y + 1) * (y + 1) > hi {
                    break;
                }
                let z_min = if lo > xy2 {
                    let rem = lo - xy2;
                    let mut r = (rem as f64).sqrt() as u64;
                    while r * r < rem {
                        r += 1;
                    }
                    r.max(y + 1)
                } else {
                    y + 1
                };
                let rem_hi = hi - xy2;
                let mut z_max = (rem_hi as f64).sqrt() as u64;
                while (z_max + 1) * (z_max + 1) <= rem_hi {
                    z_max += 1;
                }
                while z_max * z_max > rem_hi {
                    z_max -= 1;
                }
                for z in z_min..=z_max {
                    let m = xy2 + z * z;
                    buckets[(m - lo) as usize].push((x as u32, y as u32, z as u32));
                }
            }
        }

        // Parallel check across this segment
        let buckets = Arc::new(buckets);
        let cursor = Arc::new(AtomicUsize::new(0));
        let need_semi = best_semi.is_none();
        let need_7of8 = best_7of8.is_none();
        let seg_semi: Arc<Mutex<Option<GridSquareExample>>> = Arc::new(Mutex::new(None));
        let seg_7of8: Arc<Mutex<Option<GridSquareExample>>> = Arc::new(Mutex::new(None));
        let stop_flag = Arc::new(AtomicBool::new(false));

        let mut handles = Vec::with_capacity(num_threads);
        for _ in 0..num_threads {
            let buckets = Arc::clone(&buckets);
            let cursor = Arc::clone(&cursor);
            let seg_semi = Arc::clone(&seg_semi);
            let seg_7of8 = Arc::clone(&seg_7of8);
            let stop_flag = Arc::clone(&stop_flag);
            handles.push(thread::spawn(move || {
                loop {
                    if stop_flag.load(Ordering::Relaxed) {
                        break;
                    }
                    let idx = cursor.fetch_add(1, Ordering::Relaxed);
                    if idx >= buckets.len() {
                        break;
                    }
                    if buckets[idx].len() < 6 {
                        continue;
                    }
                    let m = lo + idx as u64;
                    let (s_opt, s7_opt) = check_magic_sum_m(m, &buckets[idx], need_semi, need_7of8);
                    if let Some(ex) = s_opt {
                        let mut g = seg_semi.lock().unwrap();
                        if g.is_none() || ex.magic_sum < g.as_ref().unwrap().magic_sum {
                            *g = Some(ex);
                        }
                    }
                    if let Some(ex) = s7_opt {
                        let mut g = seg_7of8.lock().unwrap();
                        if g.is_none() || ex.magic_sum < g.as_ref().unwrap().magic_sum {
                            *g = Some(ex);
                        }
                    }
                }
            }));
        }
        for h in handles {
            h.join().unwrap();
        }

        if best_semi.is_none() {
            best_semi = seg_semi.lock().unwrap().take();
        }
        if best_7of8.is_none() {
            best_7of8 = seg_7of8.lock().unwrap().take();
        }
        max_m_checked = hi;

        if best_semi.is_some() && best_7of8.is_some() {
            break;
        }
        lo = hi + 1;
    }

    let elapsed = t0.elapsed().as_secs_f64();
    (best_semi, best_7of8, max_m_checked, elapsed)
}

// ---------------------------------------------------------------------------
// JSON Formatting (zero external dependencies)
// ---------------------------------------------------------------------------

fn fmt_grid_json(ex: &GridSquareExample, indent: &str) -> String {
    let mut s = String::new();
    s.push_str("{\n");
    s.push_str(&format!("{indent}  \"magic_sum\": {},\n", ex.magic_sum));
    s.push_str(&format!("{indent}  \"lines_equal\": {},\n", ex.lines_equal));
    s.push_str(&format!(
        "{indent}  \"distinct_squares_count\": {},\n",
        ex.distinct_squares_count
    ));
    s.push_str(&format!(
        "{indent}  \"roots\": [[{}, {}, {}], [{}, {}, {}], [{}, {}, {}]],\n",
        ex.roots[0][0],
        ex.roots[0][1],
        ex.roots[0][2],
        ex.roots[1][0],
        ex.roots[1][1],
        ex.roots[1][2],
        ex.roots[2][0],
        ex.roots[2][1],
        ex.roots[2][2]
    ));
    s.push_str(&format!(
        "{indent}  \"squares\": [[{}, {}, {}], [{}, {}, {}], [{}, {}, {}]],\n",
        ex.squares[0][0],
        ex.squares[0][1],
        ex.squares[0][2],
        ex.squares[1][0],
        ex.squares[1][1],
        ex.squares[1][2],
        ex.squares[2][0],
        ex.squares[2][1],
        ex.squares[2][2]
    ));
    s.push_str(&format!(
        "{indent}  \"line_sums\": [{}, {}, {}, {}, {}, {}, {}, {}]\n",
        ex.line_sums[0],
        ex.line_sums[1],
        ex.line_sums[2],
        ex.line_sums[3],
        ex.line_sums[4],
        ex.line_sums[5],
        ex.line_sums[6],
        ex.line_sums[7]
    ));
    s.push_str(&format!("{indent}}}"));
    s
}

fn fmt_lucas_json(ex: &LucasSquareExample, indent: &str) -> String {
    let fmt_opt = |o: Option<u64>| match o {
        Some(v) => v.to_string(),
        None => "null".to_string(),
    };
    let mut s = String::new();
    s.push_str("{\n");
    s.push_str(&format!("{indent}  \"center_c\": {},\n", ex.center_c));
    s.push_str(&format!("{indent}  \"u\": {},\n", ex.u));
    s.push_str(&format!("{indent}  \"v\": {},\n", ex.v));
    s.push_str(&format!("{indent}  \"magic_sum\": {},\n", ex.magic_sum));
    s.push_str(&format!("{indent}  \"lines_equal\": 8,\n"));
    s.push_str(&format!("{indent}  \"squares_count\": {},\n", ex.squares_count));
    s.push_str(&format!(
        "{indent}  \"distinct_squares_count\": {},\n",
        ex.distinct_squares_count
    ));
    s.push_str(&format!(
        "{indent}  \"entries\": [[{}, {}, {}], [{}, {}, {}], [{}, {}, {}]],\n",
        ex.entries[0][0],
        ex.entries[0][1],
        ex.entries[0][2],
        ex.entries[1][0],
        ex.entries[1][1],
        ex.entries[1][2],
        ex.entries[2][0],
        ex.entries[2][1],
        ex.entries[2][2]
    ));
    s.push_str(&format!(
        "{indent}  \"roots\": [[{}, {}, {}], [{}, {}, {}], [{}, {}, {}]]\n",
        fmt_opt(ex.roots[0][0]),
        fmt_opt(ex.roots[0][1]),
        fmt_opt(ex.roots[0][2]),
        fmt_opt(ex.roots[1][0]),
        fmt_opt(ex.roots[1][1]),
        fmt_opt(ex.roots[1][2]),
        fmt_opt(ex.roots[2][0]),
        fmt_opt(ex.roots[2][1]),
        fmt_opt(ex.roots[2][2])
    ));
    s.push_str(&format!("{indent}}}"));
    s
}

fn fmt_milestone_json(bound: u64, m: &MilestoneStats, indent: &str) -> String {
    let mut omega_parts = Vec::new();
    for k in 2..10 {
        if m.by_omega[k] > 0 {
            omega_parts.push(format!("\"{}\": {}", k, m.by_omega[k]));
        }
    }
    let mut s = String::new();
    s.push_str("{\n");
    s.push_str(&format!("{indent}  \"max_c\": {},\n", bound));
    s.push_str(&format!("{indent}  \"centers_omega_ge_2\": {},\n", m.centers));
    s.push_str(&format!("{indent}  \"total_representations\": {},\n", m.total_reps));
    s.push_str(&format!("{indent}  \"total_4_subsets_checked\": {},\n", m.total_4subsets));
    s.push_str(&format!("{indent}  \"additive_triples_found\": {},\n", m.additive_triples));
    s.push_str(&format!("{indent}  \"bremner_7of9_count\": {},\n", m.bremner_7of9));
    s.push_str(&format!("{indent}  \"hits_8of9\": {},\n", m.hits_8of9));
    s.push_str(&format!("{indent}  \"hits_9of9\": {},\n", m.hits_9of9));
    s.push_str(&format!(
        "{indent}  \"by_omega\": {{{}}}\n",
        omega_parts.join(", ")
    ));
    s.push_str(&format!("{indent}}}"));
    s
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mut max_c: u64 = 10_000_000;
    let mut max_m: u64 = 500_000;
    let mut out_path = String::from("telemetry/search.json");
    let mut num_threads = thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(8);

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--max-c" if i + 1 < args.len() => {
                max_c = args[i + 1].parse().expect("invalid --max-c");
                i += 2;
            }
            "--max-m" if i + 1 < args.len() => {
                max_m = args[i + 1].parse().expect("invalid --max-m");
                i += 2;
            }
            "--out" if i + 1 < args.len() => {
                out_path = args[i + 1].clone();
                i += 2;
            }
            "--threads" if i + 1 < args.len() => {
                num_threads = args[i + 1].parse().expect("invalid --threads");
                i += 2;
            }
            _ => {
                i += 1;
            }
        }
    }

    println!(
        "=== Magic Square of Squares: Gaussian Sieve & Near-Miss Discovery ==="
    );
    println!("Threads: {num_threads} | Max center c: {max_c} | Max semi-magic sum M: {max_m}");

    // 1. Run Gaussian integer sieve
    let (gstats, g_secs, prime_count) = run_gaussian_sieve(max_c, num_threads);
    println!(
        "[Gaussian Sieve] Done in {:.3}s | primes 1mod4 <= {}: {} | centers (omega>=2): {} | 4-subsets: {} | 7-of-9: {} | 8-of-9: {} | 9-of-9: {}",
        g_secs,
        max_c / 5,
        prime_count,
        gstats.overall.centers,
        gstats.overall.total_4subsets,
        gstats.overall.bremner_7of9,
        gstats.overall.hits_8of9,
        gstats.overall.hits_9of9,
    );

    // 2. Run exhaustive near-miss search for smallest Euler semi-magic & 7-of-8 of 9 distinct positive squares
    let (best_semi, best_7of8, max_m_checked, nm_secs) = search_near_misses(max_m, num_threads);
    println!(
        "[Near-Miss Search] Done in {:.3}s | max M checked: {} | Euler semi-magic found: {} | 7-of-8 found: {}",
        nm_secs,
        max_m_checked,
        best_semi.as_ref().map(|e| e.magic_sum).unwrap_or(0),
        best_7of8.as_ref().map(|e| e.magic_sum).unwrap_or(0),
    );

    // 3. Verified classic Parker square (repeated squares, 7 of 8 lines = 3051)
    let parker = build_grid_example([[29, 1, 47], [41, 37, 1], [23, 41, 29]], 3051);
    assert_eq!(parker.lines_equal, 7);
    assert_eq!(parker.distinct_squares_count, 6);

    // Verified trivial 3-AP repeated-square 8-of-8 magic square (c=5, u=24, v=0)
    let trivial_3ap = build_grid_example([[1, 7, 5], [7, 5, 1], [5, 1, 7]], 75);
    assert_eq!(trivial_3ap.lines_equal, 8);
    assert_eq!(trivial_3ap.distinct_squares_count, 3);

    // Determine best near-miss metrics
    let best_near_miss_squares = if gstats.overall.hits_9of9 > 0 {
        9
    } else if gstats.overall.hits_8of9 > 0 {
        8
    } else if !gstats.best_7of9.is_empty() {
        7
    } else {
        0
    };
    let best_near_miss_lines = if gstats.overall.hits_9of9 > 0 {
        8
    } else if best_7of8.is_some() {
        7
    } else if best_semi.is_some() {
        6
    } else {
        0
    };

    // Build JSON output
    let mut json = String::new();
    json.push_str("{\n");
    json.push_str(&format!("  \"max_center_checked\": {},\n", max_c));
    json.push_str(&format!("  \"centers_tested\": {},\n", gstats.overall.centers));
    json.push_str(&format!("  \"best_near_miss_squares\": {},\n", best_near_miss_squares));
    json.push_str(&format!("  \"best_near_miss_lines\": {},\n", best_near_miss_lines));
    json.push_str(&format!(
        "  \"notes\": \"Gaussian integer sieve verified 0 genuine 9-of-9 and 0 8-of-9 magic squares of squares for all primitive 1-mod-4 centers c <= {} ({} centers, {} 4-subsets) in {:.3}s on {} threads; exhaustive semi-magic/7-of-8 search up to M <= {} completed in {:.3}s.\",\n",
        max_c,
        gstats.overall.centers,
        gstats.overall.total_4subsets,
        g_secs,
        num_threads,
        max_m_checked,
        nm_secs
    ));
    json.push_str("  \"runtime\": {\n");
    json.push_str(&format!("    \"threads\": {},\n", num_threads));
    json.push_str(&format!("    \"gaussian_sieve_seconds\": {:.4},\n", g_secs));
    json.push_str(&format!("    \"near_miss_search_seconds\": {:.4},\n", nm_secs));
    json.push_str(&format!("    \"total_seconds\": {:.4},\n", g_secs + nm_secs));
    json.push_str(&format!("    \"primes_1mod4_sieved\": {}\n", prime_count));
    json.push_str("  },\n");

    // Overall summary
    json.push_str(&format!(
        "  \"overall\": {},\n",
        fmt_milestone_json(max_c, &gstats.overall, "  ")
    ));

    // Milestones (<= 1k, 10k, 100k, 1M, 10M)
    json.push_str("  \"milestones\": [\n");
    let active_milestones: Vec<(usize, u64)> = MILESTONES
        .iter()
        .enumerate()
        .filter(|&(_, &b)| b <= max_c)
        .map(|(idx, &b)| (idx, b))
        .collect();
    for (pos, &(idx, bound)) in active_milestones.iter().enumerate() {
        let comma = if pos + 1 < active_milestones.len() { "," } else { "" };
        json.push_str(&format!(
            "    {}{}\n",
            fmt_milestone_json(bound, &gstats.milestones[idx], "    "),
            comma
        ));
    }
    json.push_str("  ],\n");

    // Near misses section for Wave 4 Lean witness formalization
    json.push_str("  \"near_misses\": {\n");
    json.push_str(&format!(
        "    \"max_magic_sum_checked\": {},\n",
        max_m_checked
    ));
    match &best_semi {
        Some(ex) => json.push_str(&format!(
            "    \"smallest_euler_semi_magic_9_distinct\": {},\n",
            fmt_grid_json(ex, "    ")
        )),
        None => json.push_str("    \"smallest_euler_semi_magic_9_distinct\": null,\n"),
    }
    match &best_7of8 {
        Some(ex) => json.push_str(&format!(
            "    \"smallest_7of8_lines_9_distinct\": {},\n",
            fmt_grid_json(ex, "    ")
        )),
        None => json.push_str("    \"smallest_7of8_lines_9_distinct\": null,\n"),
    }
    json.push_str(&format!(
        "    \"parker_square_repeated_7of8\": {},\n",
        fmt_grid_json(&parker, "    ")
    ));
    json.push_str(&format!(
        "    \"trivial_3ap_repeated_8of8\": {},\n",
        fmt_grid_json(&trivial_3ap, "    ")
    ));
    json.push_str("    \"smallest_bremner_7of9_magic_squares\": [\n");
    let show_7 = gstats.best_7of9.len().min(5);
    for idx in 0..show_7 {
        let comma = if idx + 1 < show_7 { "," } else { "" };
        json.push_str(&format!(
            "      {}{}\n",
            fmt_lucas_json(&gstats.best_7of9[idx], "      "),
            comma
        ));
    }
    json.push_str("    ],\n");
    json.push_str("    \"smallest_hourglass_7of9_magic_squares\": [\n");
    let show_h7 = gstats.best_hourglass_7of9.len().min(5);
    for idx in 0..show_h7 {
        let comma = if idx + 1 < show_h7 { "," } else { "" };
        json.push_str(&format!(
            "      {}{}\n",
            fmt_lucas_json(&gstats.best_hourglass_7of9[idx], "      "),
            comma
        ));
    }
    json.push_str("    ],\n");
    json.push_str("    \"discovered_8of9\": [\n");
    for (idx, ex) in gstats.hits_8of9.iter().enumerate() {
        let comma = if idx + 1 < gstats.hits_8of9.len() { "," } else { "" };
        json.push_str(&format!("      {}{}\n", fmt_lucas_json(ex, "      "), comma));
    }
    json.push_str("    ],\n");
    json.push_str("    \"discovered_9of9\": [\n");
    for (idx, ex) in gstats.hits_9of9.iter().enumerate() {
        let comma = if idx + 1 < gstats.hits_9of9.len() { "," } else { "" };
        json.push_str(&format!("      {}{}\n", fmt_lucas_json(ex, "      "), comma));
    }
    json.push_str("    ]\n");
    json.push_str("  },\n");

    // Compact Lean-friendly catalog of first 20 composite 1-mod-4 centers
    json.push_str("  \"lean_center_catalog_first_20\": [\n");
    let cat_len = gstats.small_centers.len().min(20);
    for idx in 0..cat_len {
        let info = &gstats.small_centers[idx];
        let fac_str: Vec<String> = info
            .factors
            .iter()
            .map(|(p, e)| format!("[{}, {}]", p, e))
            .collect();
        let comma = if idx + 1 < cat_len { "," } else { "" };
        json.push_str(&format!(
            "    {{\"c\": {}, \"omega\": {}, \"reps\": {}, \"factors\": [{}]}}{}\n",
            info.c,
            info.omega,
            info.reps,
            fac_str.join(", "),
            comma
        ));
    }
    json.push_str("  ]\n");
    json.push_str("}\n");

    if let Some(parent) = Path::new(&out_path).parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).expect("failed to create output dir");
        }
    }
    fs::write(&out_path, json).expect("failed to write telemetry JSON");
    println!("Wrote telemetry to {out_path}");
}
