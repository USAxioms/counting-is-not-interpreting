"""Cognitive State Ledger: compact, append-only, SHA-256 hash-chained operational records."""

import hashlib
import json

GENESIS = "0" * 64


def canon(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("ascii")


def entry_hash(entry_without_hash):
    return hashlib.sha256(canon(entry_without_hash)).hexdigest()


class CSL:
    def __init__(self):
        self.entries = []
        self.head = GENESIS

    def append(self, sid, cycle, parent, phase, binding, values, inv):
        entry = {
            "sid": sid,
            "cyc": cycle,
            "par": parent,
            "ph": phase,
            "bind": binding,
            "val": values,
            "inv": inv,
            "prev": self.head,
        }
        entry["hash"] = entry_hash(entry)
        self.entries.append(entry)
        self.head = entry["hash"]
        return entry


def verify(entries):
    """Recompute the whole chain. Returns (ok, head)."""
    head = GENESIS
    for e in entries:
        body = {k: v for k, v in e.items() if k != "hash"}
        if body.get("prev") != head:
            return False, head
        if entry_hash(body) != e.get("hash"):
            return False, head
        head = e["hash"]
    return True, head


def dumps_lines(entries):
    return b"".join(canon(e) + b"\n" for e in entries)
