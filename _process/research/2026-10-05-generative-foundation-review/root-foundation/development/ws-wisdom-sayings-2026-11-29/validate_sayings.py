#!/usr/bin/env python3
"""Moved to tools/research/wisdom.py on 30 November 2026 (row WS, rule 9: one mechanism, not two).

This file only keeps the old command working while rows still call it:
    python3 -I <this file> <folder> [--with <folder> ...]
runs `python3 -B tools/research/wisdom.py check <folder> ...`. It can go once no row calls this path.
"""
import os
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), *([os.pardir] * 6)))
sys.path.insert(0, os.path.join(ROOT, 'tools', 'research'))

import wisdom  # noqa: E402

if __name__ == '__main__':
    sys.exit(wisdom.main(sys.argv[1:]))
