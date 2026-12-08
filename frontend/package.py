"""Case package loader and FlagTree Ascend ABI parameter binder."""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
from typing import Any, Dict, List, Optional

from frontend.parser import KernelFunc, parse_linalg_mlir


@dataclass
class KernelSide:
    mlir_path: Path
    mlir_sha256: str
    kernel: KernelFunc
    grid: List[int]
    arguments: List[Dict[str, Any]]
    source_ttir: Optional[str] = None
    expected_verdict: Optional[str] = None


@dataclass
class CasePackage:
    case_id: str
    case_dir: Path
    mode: str
    origin: str
    description: str
    expected_verdict: str
    proof_module: str
    buffers: Dict[str, Dict[str, Any]]
    inputs: List[str]
    outputs: Dict[str, Dict[str, Any]]
    spec_kind: Optional[str] = None
    before: Optional[KernelSide] = None
    after: Optional[KernelSide] = None
    kernel: Optional[KernelSide] = None
    oob_control: Optional[KernelSide] = None


def _load_side(case_dir: Path, side_dict: Dict[str, Any]) -> KernelSide:
    mlir_path = case_dir / side_dict["mlir_path"]
    raw_bytes = mlir_path.read_bytes()
    actual_sha = hashlib.sha256(raw_bytes).hexdigest()
    recorded_sha = side_dict.get("mlir_sha256")
    if recorded_sha and actual_sha != recorded_sha:
        raise ValueError(f"SHA-256 mismatch on {mlir_path}: expected {recorded_sha}, got {actual_sha}")
    kernel = parse_linalg_mlir(raw_bytes.decode("utf-8"))
    return KernelSide(
        mlir_path=mlir_path,
        mlir_sha256=actual_sha,
        kernel=kernel,
        grid=side_dict["grid"],
        arguments=side_dict["arguments"],
        source_ttir=side_dict.get("source_ttir"),
        expected_verdict=side_dict.get("expected_verdict"),
    )


def load_case(case_dir: Path) -> CasePackage:
    case_dir = Path(case_dir).resolve()
    meta = json.loads((case_dir / "case.json").read_text(encoding="utf-8"))
    if meta.get("schema") != "linalg-verify-case-v1":
        raise ValueError(f"Unsupported case schema in {case_dir / 'case.json'}")
    pkg = CasePackage(
        case_id=meta["case_id"],
        case_dir=case_dir,
        mode=meta["mode"],
        origin=meta["origin"],
        description=meta["description"],
        expected_verdict=meta["expected_verdict"],
        proof_module=meta["proof_module"],
        buffers=meta["buffers"],
        inputs=meta["inputs"],
        outputs=meta["outputs"],
        spec_kind=meta.get("spec_kind"),
    )
    if "before" in meta:
        pkg.before = _load_side(case_dir, meta["before"])
    if "after" in meta:
        pkg.after = _load_side(case_dir, meta["after"])
    if "kernel" in meta:
        pkg.kernel = _load_side(case_dir, meta["kernel"])
    if "oob_control" in meta:
        pkg.oob_control = _load_side(case_dir, meta["oob_control"])
    return pkg


def bind_ascend_launch_args(side: KernelSide, grid: List[int], pid: List[int]) -> Dict[str, Any]:
    """Bind synthetic Ascend SyncBlockLock/Workspace + program args + grid/pid runtime args."""
    params = side.kernel.params
    orig_args = side.arguments
    expected_len = 2 + len(orig_args) + 6
    if len(params) != expected_len:
        raise ValueError(
            f"Ascend ABI arity mismatch on {side.kernel.name}: "
            f"{len(params)} params != 2 + {len(orig_args)} + 6"
        )
    env: Dict[str, Any] = {}
    env[params[0].name] = ("memref", "__sync_block_lock")
    env[params[1].name] = ("memref", "__workspace")
    for idx, arg in enumerate(orig_args):
        p = params[2 + idx]
        if "buffer" in arg:
            env[p.name] = ("memref", arg["buffer"], arg.get("offset", 0))
        else:
            env[p.name] = ("scalar", arg["type"], arg["value"])
    trailing = [grid[0], grid[1], grid[2], pid[0], pid[1], pid[2]]
    for j, val in enumerate(trailing):
        p = params[2 + len(orig_args) + j]
        env[p.name] = ("scalar", "i32", val)
    return env
