# Paper 15 — Alignment as Open-Interface Viability (`PP6`)

[Paper Collection Home](../README.md) · **Manuscript:** [paper15-compositional-alignment-formal-answer-and-five-walls.md](paper15-compositional-alignment-formal-answer-and-five-walls.md) · **Citations Manifest:** [citations.json](citations.json) · **Verifier:** [verify_citations.py](verify_citations.py)

This directory contains **Paper 15** (`PP6`, `order: 153`), presenting our formal, architectural, and empirical answer to the AI alignment problem alongside an unflinching account of the **five hard open walls** verified by our own impossibility theorems and pre-registered empirical defeats.

## Reproduction Commands (Strict Local `-B -O`)

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O papers/compositional-alignment-formal-answer-and-five-walls/verify_citations.py --strict-lines
PYTHONDONTWRITEBYTECODE=1 python3 -B -O papers/verify_collection.py --gate
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest discover -s tools/research/tests -p 'test_paper_collection.py' -v
```
