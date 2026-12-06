module

public import AstralPro2.Search.Algorithm

/-!
# The work of ASTRAL-Pro 2 grows linearly with the number of genes

Zhang, Mirarab 2022, Section 1: the algorithm of ASTRAL-Pro 2 "reduces the asymptotic running time
growth from quadratic to linear with respect to the number of genes".

The algorithm reads the gene trees only through the weights of tripartitions,
`W(A|B|D) = Phylogenetics.tripartitionWeight w A B D`, and for the per-locus score each is a sum
over the gene trees of the weight for one gene tree (`AstralPro2.tripartitionWeight_plWeight`). A
run of the
algorithm asks for the weights of a set of tripartitions (`runQueries`):

* each placement, of `i` on a tree on `C`, those of the nodes of all placements, a node `(U, A)`
  standing for `A | U \ A | insert i C \ U` (`greedyQueries`);
* each step of the nearest-neighbor interchanges, those of the nodes of the current tree and of its
  neighbors, rooted at `x₀`, a node `(U, A)` standing for `A | U \ A | Uᶜ` (`nniQueries`);
* the final dynamic program, those of the nodes of the greedy trees (`finalQueries`).

Its output depends on the weights only through these (`astralPro2_congr`), and there are at most
`F(n, r, b) = 1000 r (b + 2) n⁴` of them for `n` species, `r` rounds and a budget of `b`
interchanges (`card_runQueries_le`), however many gene trees there are. So the work of a run is
at most `k F(n, r, b)` evaluations of the weight of a tripartition for one gene tree: linear in the
number `k` of gene trees. The cost of one such evaluation, which ASTRAL-Pro 2 computes with counters
on the gene tree, is not modelled.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace AstralPro2

open Phylogenetics External.ZhangMirarab2022

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A tripartition `A | B | D`, as a triple. -/
abbrev Tripartition (X : Type*) := Finset X × Finset X × Finset X

/-- The weight of a tripartition. -/
def tripWeight (w : QuartetTree X → ℝ) (q : Tripartition X) : ℝ :=
  tripartitionWeight w q.1 q.2.1 q.2.2

/-- The tripartitions that a round of placements asks for: at each placement of `i` on the tree on
`C`, the nodes of all placements, a node `(U, A)` standing for `A | U \ A | insert i C \ U`. -/
def greedyQueries (w : QuartetTree X → ℝ) : Finset X × Finset (Finset X) → List X →
    Finset (Tripartition X)
  | _, [] => ∅
  | (C, R), i :: rest =>
    (placementNodes R i).image (fun p => (p.2, p.1 \ p.2, insert i C \ p.1)) ∪
      greedyQueries w (insert i C, placeBest w R C i) rest

/-- The tripartitions of the nodes of a tree rooted at `x₀`: a node `(U, A)` stands for
`A | U \ A | Uᶜ`. -/
def treeQueries (x₀ : X) (T : Finset (Finset X)) : Finset (Tripartition X) :=
  (rootedNodes (rootedAt T x₀)).image fun p => (p.2, p.1 \ p.2, p.1ᶜ)

/-- The tripartitions that the nearest-neighbor interchanges ask for: at each step, those of the
current tree and of its neighbors. -/
def nniQueries (w : QuartetTree X → ℝ) (x₀ : X) : ℕ → Finset (Finset X) → Finset (Tripartition X)
  | 0, _ => ∅
  | b + 1, T =>
    treeQueries x₀ T ∪ (nniNeighbors T).biUnion (treeQueries x₀) ∪
      if ∃ T' ∈ nniNeighbors T, quartetSupport w T < quartetSupport w T' then
        nniQueries w x₀ b (bestNeighbor (quartetSupport w) T)
      else ∅

/-- The tripartitions that a round asks for: its placements, then its interchanges. -/
def roundQueries (w : QuartetTree X → ℝ) (x₀ : X) (b : ℕ) : List X → Finset (Tripartition X)
  | [] => ∅
  | x :: rest =>
    greedyQueries w ({x}, {{x}}) rest ∪ nniQueries w x₀ b (unroot (greedyTree w (x :: rest)))

/-- The tripartitions that the final dynamic program asks for: those of the nodes of the greedy
trees. -/
def finalQueries (x₀ : X) {r : ℕ} (T : Fin r → Finset (Finset X)) : Finset (Tripartition X) :=
  (finalNodes x₀ T).image fun p => (p.2, p.1 \ p.2, p.1ᶜ)

/-- The tripartitions that a run of ASTRAL-Pro 2 with `r` rounds asks for. -/
def runQueries (w : QuartetTree X → ℝ) (x₀ : X) (b : ℕ) {r : ℕ} (orders : Fin r → List X) :
    Finset (Tripartition X) :=
  (univ.biUnion fun j => roundQueries w x₀ b (orders j)) ∪
    finalQueries x₀ fun j => greedyRound w b (orders j)

/-- **The output depends on the weights only through the tripartitions asked for**: if two weights
give the same weight to every tripartition that the run with `w` asks for, the runs return the same
tree. -/
theorem astralPro2_congr (hT3 : Theorem3 X) {w w' : QuartetTree X → ℝ} (x₀ : X) (b : ℕ) {r : ℕ}
    {orders : Fin r → List X} (hnd : ∀ j, (orders j).Nodup) (hall : ∀ j x, x ∈ orders j)
    (h : ∀ q ∈ runQueries w x₀ b orders, tripWeight w' q = tripWeight w q) :
    astralPro2 w' x₀ b orders = astralPro2 w x₀ b orders := by
  sorry

/-- **The number of tripartitions asked for does not depend on the gene trees**: a run with `r`
rounds on orders of all the `n` species and a budget of `b` interchanges asks for at most
`1000 r (b + 2) n⁴` of them, for any weights. -/
theorem card_runQueries_le (hT3 : Theorem3 X) (w : QuartetTree X → ℝ) (x₀ : X) (b : ℕ) {r : ℕ}
    {orders : Fin r → List X} (hnd : ∀ j, (orders j).Nodup) (hall : ∀ j x, x ∈ orders j) :
    (runQueries w x₀ b orders).card ≤ 1000 * r * (b + 2) * Fintype.card X ^ 4 := by
  sorry

end AstralPro2
