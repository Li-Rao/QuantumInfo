# QuantumInfo

Research on open problems in quantum information and quantum complexity. Each problem has its own directory with the manuscript, supporting files and instructions for reproducing the results.

## Problems

| Problem | Manuscript | Verification |
| --- | --- | --- |
| [PA1](PA1/) · [Catalogue entry](https://openquantumproblems.com/np/PA1) | [A classical oracle separating QMA(2) from PP](PA1/paper/separation.pdf) | [Partial Lean formalization](PA1/PAPER_TO_LEAN.md) · [Reproduction guide](PA1/REPRODUCE.md) |

The [PA1 manuscript](PA1/) is awaiting independent review. Its [AI-use statement](PA1/AI_USE.md) describes the contributions of OpenAI Codex.

## Running the checks

Run each project's commands from its own directory. For the offline integrity check and exact examples for PA1, use Python 3.9 or later.

```sh
cd PA1
python3 verify.py
```
