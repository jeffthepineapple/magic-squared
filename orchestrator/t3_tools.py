#!/usr/bin/env python3
"""CLI wrapper around T3 Code ACP MCP tools (delegate_task, task_cancel, html_preview, html_render)."""

import argparse
import json
import os
import subprocess
import sys
import uuid


TARGET_PRESETS = {
    "opus": {
        "providerInstanceId": "agy-stream",
        "model": "claude-opus-5-5",
    },
    "neon": {
        "providerInstanceId": "agy-stream",
        "model": "gemini-4-neon",
    },
}


def call_acp_mcp(tool_name: str, arguments: dict) -> dict:
    node_bin = os.environ.get("T3_ACP_MCP_NODE")
    if not node_bin:
        raise RuntimeError("T3_ACP_MCP_NODE is not set in environment")
    entrypoint = os.environ.get("T3_ACP_MCP_ENTRYPOINT", "")
    cmd = [node_bin]
    if entrypoint:
        cmd.append(entrypoint)
    cmd.extend(["acp-mcp-call", tool_name, json.dumps(arguments)])

    env = os.environ.copy()
    env["ELECTRON_RUN_AS_NODE"] = "1"

    proc = subprocess.run(cmd, env=env, capture_output=True, text=True)
    stdout = proc.stdout.strip()
    stderr = proc.stderr.strip()
    if proc.returncode != 0:
        raise RuntimeError(
            f"acp-mcp-call {tool_name} failed (rc={proc.returncode}):\nSTDOUT: {stdout}\nSTDERR: {stderr}"
        )
    if not stdout:
        return {"raw": "", "stderr": stderr}
    try:
        return json.loads(stdout)
    except json.JSONDecodeError:
        return {"raw": stdout, "stderr": stderr}


def main() -> int:
    parser = argparse.ArgumentParser(description="T3 ACP MCP CLI helper")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_del = sub.add_parser("delegate", help="Call delegate_task")
    p_del.add_argument("--preset", choices=list(TARGET_PRESETS.keys()), required=True)
    p_del.add_argument("--task-file", help="Path to task prompt text file")
    p_del.add_argument("--task", help="Inline task prompt")
    p_del.add_argument("--mode", choices=["sync", "async"], default="async")
    p_del.add_argument("--client-request-id", default=None)

    p_cancel = sub.add_parser("cancel", help="Call task_cancel")
    p_cancel.add_argument("--task-id", required=True)

    p_prev = sub.add_parser("html-preview", help="Call html_preview on an HTML file")
    p_prev.add_argument("--file", required=True)
    p_prev.add_argument("--title", default="Magic Square of Squares — Live Progress")

    p_rend = sub.add_parser("html-render", help="Call html_render on an HTML file")
    p_rend.add_argument("--file", required=True)
    p_rend.add_argument("--title", default="Magic Square of Squares — Live Progress")
    p_rend.add_argument("--height", type=int, default=1600)

    p_raw = sub.add_parser("raw", help="Raw acp-mcp-call")
    p_raw.add_argument("--tool", required=True)
    p_raw.add_argument("--args", default="{}")

    args = parser.parse_args()

    if args.cmd == "delegate":
        if args.task_file:
            with open(args.task_file, "r", encoding="utf-8") as f:
                task_text = f.read()
        elif args.task:
            task_text = args.task
        else:
            raise ValueError("Must specify --task-file or --task")
        req_id = args.client_request_id or f"req-{uuid.uuid4().hex[:12]}"
        payload = {
            "task": task_text,
            "target": TARGET_PRESETS[args.preset],
            "mode": args.mode,
            "clientRequestId": req_id,
        }
        res = call_acp_mcp("delegate_task", payload)
        print(json.dumps(res, indent=2))
        return 0

    if args.cmd == "cancel":
        res = call_acp_mcp("task_cancel", {"taskId": args.task_id})
        print(json.dumps(res, indent=2))
        return 0

    if args.cmd in ("html-preview", "html-render"):
        with open(args.file, "r", encoding="utf-8") as f:
            html_str = f.read()
        tool_name = "html_preview" if args.cmd == "html-preview" else "html_render"
        payload = {"html": html_str, "title": args.title}
        if args.cmd == "html-render":
            payload["height"] = args.height
        res = call_acp_mcp(tool_name, payload)
        # Strip base64 PNG blobs from stdout summary so logs stay compact
        sc = res.get("structuredContent", {})
        if isinstance(sc, dict) and "screenshot" in sc and isinstance(sc["screenshot"], dict):
            sc["screenshot"] = {k: v for k, v in sc["screenshot"].items() if k != "data"}
        if isinstance(res.get("content"), list):
            res["content"] = [{"type": c.get("type"), "len": len(c.get("data", ""))} for c in res["content"] if isinstance(c, dict)]
        print(json.dumps(res, indent=2))
        return 0

    if args.cmd == "raw":
        payload = json.loads(args.args)
        res = call_acp_mcp(args.tool, payload)
        print(json.dumps(res, indent=2))
        return 0

    return 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
