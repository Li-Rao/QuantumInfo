# A classical oracle separating QMA(2) from PP

**Answer to [PA1](https://openquantumproblems.com/np/PA1).** The [paper](paper/separation.pdf) constructs a decidable Boolean oracle $A$ and a unary language $L$ in $\mathsf{QMA}(2)^A$ outside $\mathsf{PP}^A$. Section 5.2 proves the relativized inclusion $\mathsf{SBQP}^A\subseteq\mathsf{PP}^A$. Thus the total promise with YES set $L$ and NO set its complement answers the question of [Grewal, Mutreja and Tomer, p. 3](https://arxiv.org/pdf/2610.06760v2#page=3). The verifier uses coherent bit queries to the same oracle as the lower bound. Its two proofs are unentangled across provers.

## Reading the argument

1. [Sections 2–4](paper/separation.pdf#page=2) explain how the three separate Boolean descriptions of a factorization protect the target matrix from low-degree tests. Proposition 4 and Theorem 7 give a bound that scales with the test's own values on NO. It applies even at exponentially small acceptance probabilities.
2. [Section 5.1](paper/separation.pdf#page=9) explains why that bound by itself leaves open sign tests. An OR of $2^n$ blocks lets both provers name one block. Theorem 8 gives two distributions on opposite sides of the OR promise with identical low-degree moments.
3. [Section 5.2](paper/separation.pdf#page=10) uses the [exact promise test](paper/separation.pdf#page=7) to find a separate failing input for each clocked majority machine. Freezing all accessible answers preserves these failures in one decidable oracle. The section ends with the simulation of SBQP in PP for the same oracle.
4. [Appendix A](paper/separation.pdf#page=13) constructs the table circuits with polynomial running time. The verifier only reads the tables. It never has to compute the map selecting a table for a given matrix. The [TeX source](paper/separation.tex) includes the references.

## Verification

The [paper-to-Lean guide](PAPER_TO_LEAN.md) covers the partial formalization and the remaining paper arguments. Read [the exported types](evidence/statements.txt), [Protocol.lean](formal/Oracle/Protocol.lean) and [Results.lean](formal/Oracle/Results.lean) together. The main finite result takes the explicit clean-input condition `Covers`. A separate grid example supplies no efficient decoder.

Run `python3 verify.py` for offline integrity checks and exact finite examples. The [instructions](REPRODUCE.md) describe the Lean replay, audit, PDF compilation, optional numerical checks and the provenance of the records.

This is an unrefereed manuscript. OpenAI Codex contributed substantially to the mathematics, formalization, checks, writing and internal review. See the [AI-use statement](AI_USE.md).
