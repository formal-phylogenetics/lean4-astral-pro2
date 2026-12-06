module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Tactic.Ring

/-!
# The counters of Algorithm S1 and the score `w_pro` of ASTRAL-Pro

**Algorithm S1** (ASTRAL-Pro 2, Supplementary Material) places species on a species tree one by
one. For the tripartition `A|B|C` of a node of the species tree, each species placed so far is
colored `A`, `B` or `C`, and every node `w` of a gene family tree carries counters `w_A, w_B, w_C`
(the numbers of species colored `A`, `B`, `C` below `w`), `w*_A, w*_B, w*_C` and `w_Q`. A global
counter `Q`, the sum of `w_Q` over the speciation nodes, is to be `w_pro(A|B|C)`, the score of
Lemma 4 of Zhang et al. (2020), the ASTRAL-Pro paper. When a species `i` changes color, the
procedures `UpdateCounters` and `RecursiveUpdate` recompute the counters of the nodes above the
leaves of `i`.

Definitions:

* `GTree`: ordered rooted binary gene family trees whose internal nodes are tagged as speciation
  or duplication; `GTree.SpeciesDisjoint`: the children of every speciation node have disjoint
  species sets, as Definition 1 of Zhang et al. (2020) requires of a tagged tree.
* `qiPro`: formula (3) of Lemma 2 of Zhang et al. (2020). `wpro`: the sum of Lemma 4 for one gene
  tree, computed with the set `M₃` passed down the tree; `wpro_eq_sum_specPositions` writes it with
  `M₃` as Lemma 2 defines it (`GTree.m3`), through the lowest common ancestors of the nodes.
* `cx`, `cstar`: the counters `w_X` and `w*_X` of a node; `line7`, `line7Corrected`, `line9`:
  lines 7 and 9 of Algorithm S1; `totalQ`: the global counter `Q`.
* `ATree`, `annotate`, `recolor`: gene trees carrying the counters at every node, and the update
  of the counters when one species changes color.

Results:

* `totalQ_qCorrected_eq_wpro`: with line 7 without its last term `C(v_X, 2) u_Y u_Z`, the global
  counter is `w_pro` on every gene tree whose speciation nodes have children with disjoint species
  sets, the left child `u` of a speciation node giving the set `M₁` of Lemma 2.
* `totalQ_qPrinted_eq`: with line 7 as printed, the global counter is the one without the last
  term plus the sum of that term over the speciation nodes.
* `totalQ_qPrinted_eq_wpro_add`: with line 7 as printed, the global counter is `w_pro` plus the
  sum of the last term over the speciation nodes.
* `exists_totalQ_qPrinted_ne_wpro`, `totalQ_qPrinted_colAB_add_colCD`: with line 7 as printed,
  the global counter differs from `w_pro` on the gene tree `((a, b), (c, d))`, and summed over the
  tripartitions of the species tree `ab|cd` it gives `2`, where `w_pro` gives `1`.
* `recolor_annotate`, `globalQ_recolor_annotate`: recomputing bottom-up the counters of the nodes
  whose subtree contains the recolored species, and keeping the others, gives the counters of the
  new coloring, for either version of line 7; `annotate_of_notMem`: the counters of a subtree
  without that species do not depend on its color. `globalQ_recolor_eq_wpro`: with line 7 without
  its last term, the global counter after the update is `w_pro` for the new coloring.
-/

@[expose] public section

open Finset

namespace AstralPro2

/-! ### Gene family trees -/

/-- An ordered rooted binary gene family tree whose leaves are labelled by species of `S`. Each
internal node is tagged: `spec = true` for a speciation node, `spec = false` for a duplication
node. -/
inductive GTree (S : Type*) where
  /-- A leaf, a gene copy of the species `s`. -/
  | leaf (s : S)
  /-- An internal node with its tag, its left subtree `l` and its right subtree `r`. -/
  | node (spec : Bool) (l r : GTree S)

namespace GTree

variable {S : Type*}

/-- Every internal node is a speciation node. -/
def AllSpeciation : GTree S → Prop
  | leaf _ => True
  | node spec l r => spec = true ∧ l.AllSpeciation ∧ r.AllSpeciation

/-! #### Positions

A position is the path from the root to a node, `false` for a step to the left child and `true`
for a step to the right child. -/

/-- The subtree rooted at the position `p`, or `none` if `p` is not a position of the tree. -/
def subtreeAt : GTree S → List Bool → Option (GTree S)
  | T, [] => some T
  | leaf _, _ :: _ => none
  | node _ l _, false :: p => l.subtreeAt p
  | node _ _ r, true :: p => r.subtreeAt p

/-- The tag of the node at the position `p`: `some true` for a speciation node, `some false` for
a duplication node, `none` for a leaf or a position that is not in the tree. -/
def tagAt (T : GTree S) (p : List Bool) : Option Bool :=
  match T.subtreeAt p with
  | some (node spec _ _) => some spec
  | _ => none

/-- The positions of the leaves. -/
def leafPositions : GTree S → Finset (List Bool)
  | leaf _ => {[]}
  | node _ l r => l.leafPositions.image (List.cons false) ∪ r.leafPositions.image (List.cons true)

/-- The positions of the speciation nodes. -/
def specPositions : GTree S → Finset (List Bool)
  | leaf _ => ∅
  | node spec l r => (if spec then {[]} else ∅) ∪
      (l.specPositions.image (List.cons false) ∪ r.specPositions.image (List.cons true))

@[simp] theorem subtreeAt_nil (T : GTree S) : T.subtreeAt [] = some T := by
  cases T <;> rfl

@[simp] theorem subtreeAt_leaf_cons (s : S) (b : Bool) (p : List Bool) :
    (leaf s).subtreeAt (b :: p) = none := by
  cases b <;> rfl

@[simp] theorem subtreeAt_node_false (spec : Bool) (l r : GTree S) (p : List Bool) :
    (node spec l r).subtreeAt (false :: p) = l.subtreeAt p := rfl

@[simp] theorem subtreeAt_node_true (spec : Bool) (l r : GTree S) (p : List Bool) :
    (node spec l r).subtreeAt (true :: p) = r.subtreeAt p := rfl

@[simp] theorem tagAt_leaf (s : S) (p : List Bool) : (leaf s).tagAt p = none := by
  cases p with
  | nil => rfl
  | cons b p => cases b <;> rfl

@[simp] theorem tagAt_node_nil (spec : Bool) (l r : GTree S) :
    (node spec l r).tagAt [] = some spec := rfl

@[simp] theorem tagAt_node_false (spec : Bool) (l r : GTree S) (p : List Bool) :
    (node spec l r).tagAt (false :: p) = l.tagAt p := rfl

@[simp] theorem tagAt_node_true (spec : Bool) (l r : GTree S) (p : List Bool) :
    (node spec l r).tagAt (true :: p) = r.tagAt p := rfl

/-- The leaf positions are the positions where the subtree is a leaf. -/
theorem mem_leafPositions {T : GTree S} {q : List Bool} :
    q ∈ T.leafPositions ↔ ∃ s, T.subtreeAt q = some (leaf s) := by
  induction T generalizing q with
  | leaf s => cases q <;> simp [leafPositions]
  | node spec l r ihl ihr =>
    cases q with
    | nil => simp [leafPositions]
    | cons b q => cases b <;> simp [leafPositions, ihl, ihr]

/-- The positions of the speciation nodes are the positions tagged as speciation. -/
theorem mem_specPositions {T : GTree S} {p : List Bool} :
    p ∈ T.specPositions ↔ T.tagAt p = some true := by
  induction T generalizing p with
  | leaf s => simp [specPositions]
  | node spec l r ihl ihr =>
    cases p with
    | nil => cases spec <;> simp [specPositions]
    | cons b p => cases b <;> cases spec <;> simp [specPositions, ihl, ihr]

/-! #### Species -/

variable [DecidableEq S]

/-- The species of the leaves of a gene tree, as a set: `α_G` of its leaves. -/
def species : GTree S → Finset S
  | leaf s => {s}
  | node _ l r => l.species ∪ r.species

/-- The children of every speciation node have disjoint species sets: the condition under which
Definition 1 of Zhang et al. (2020) allows a node to be tagged as speciation. -/
def SpeciesDisjoint : GTree S → Prop
  | leaf _ => True
  | node spec l r =>
      (spec = true → Disjoint l.species r.species) ∧ l.SpeciesDisjoint ∧ r.SpeciesDisjoint

/-- The species below the position `p` (`∅` if `p` is not a position of the tree); for the
position of a leaf, the singleton of its species. -/
def speciesAt (T : GTree S) (p : List Bool) : Finset S :=
  match T.subtreeAt p with
  | some t => t.species
  | none => ∅

@[simp] theorem speciesAt_nil (T : GTree S) : T.speciesAt [] = T.species := by
  simp [speciesAt]

@[simp] theorem speciesAt_node_false (spec : Bool) (l r : GTree S) (p : List Bool) :
    (node spec l r).speciesAt (false :: p) = l.speciesAt p := rfl

@[simp] theorem speciesAt_node_true (spec : Bool) (l r : GTree S) (p : List Bool) :
    (node spec l r).speciesAt (true :: p) = r.speciesAt p := rfl

/-- The species of a tree are the species of its leaf positions. -/
theorem biUnion_leafPositions_speciesAt (T : GTree S) :
    T.leafPositions.biUnion T.speciesAt = T.species := by
  induction T with
  | leaf s => simp [leafPositions, species]
  | node spec l r ihl ihr =>
    simp [leafPositions, species, union_biUnion, image_biUnion, ihl, ihr]

end GTree

/-! ### The longest common prefix -/

/-- The longest common prefix of two lists. -/
def lcp {α : Type*} [DecidableEq α] : List α → List α → List α
  | a :: p, b :: q => if a = b then a :: lcp p q else []
  | _, _ => []

section lcp

variable {α : Type*} [DecidableEq α]

@[simp] theorem lcp_cons_cons (a : α) (p q : List α) : lcp (a :: p) (a :: q) = a :: lcp p q := by
  simp [lcp]

theorem lcp_prefix_left (p q : List α) : lcp p q <+: p := by
  induction p generalizing q with
  | nil => simp [lcp]
  | cons a p ih =>
    cases q with
    | nil => simp [lcp]
    | cons b q =>
      unfold lcp
      split_ifs
      · exact (List.prefix_cons_inj a).2 (ih q)
      · exact List.nil_prefix

theorem lcp_prefix_right (p q : List α) : lcp p q <+: q := by
  induction p generalizing q with
  | nil => simp [lcp]
  | cons a p ih =>
    cases q with
    | nil => simp [lcp]
    | cons b q =>
      unfold lcp
      split_ifs with h
      · subst h
        exact (List.prefix_cons_inj a).2 (ih q)
      · exact List.nil_prefix

/-- `lcp p q` is the longest common prefix: every common prefix of `p` and `q` is a prefix of it. -/
theorem prefix_lcp {r p q : List α} (hp : r <+: p) (hq : r <+: q) : r <+: lcp p q := by
  induction r generalizing p q with
  | nil => exact List.nil_prefix
  | cons c r ih =>
    cases p with
    | nil => simp at hp
    | cons a p =>
      cases q with
      | nil => simp at hq
      | cons b q =>
        rw [List.cons_prefix_cons] at hp hq
        obtain ⟨rfl, hp⟩ := hp
        obtain ⟨rfl, hq⟩ := hq
        rw [lcp_cons_cons]
        exact (List.prefix_cons_inj c).2 (ih hp hq)

end lcp

namespace GTree

variable {S : Type*} [DecidableEq S]

/-- The set `M₃` of Lemma 2 of Zhang et al. (2020) for the node `w` at the position `p`: the
species `α_G(z)` of the leaves `z` not below `w` (the position of `z` does not extend `p`) such
that the lowest common ancestor of `w` and `z` (at the longest common prefix of their positions)
is tagged as speciation. -/
def m3 (T : GTree S) (p : List Bool) : Finset S :=
  (T.leafPositions.filter fun q => ¬ p <+: q ∧ T.tagAt (lcp p q) = some true).biUnion T.speciesAt

/-- A species is in `M₃` of the node at the position `p` if and only if it is the species of a leaf
at a position `q` that does not extend `p` and whose longest common prefix with `p` is the position
of a speciation node. -/
theorem mem_m3 {T : GTree S} {p : List Bool} {s : S} :
    s ∈ T.m3 p ↔
      ∃ q, T.subtreeAt q = some (leaf s) ∧ ¬ p <+: q ∧ T.tagAt (lcp p q) = some true := by
  simp only [m3, mem_biUnion, mem_filter, mem_leafPositions]
  constructor
  · rintro ⟨q, ⟨⟨s', hq⟩, hp, ht⟩, hs⟩
    simp only [speciesAt, hq, species, mem_singleton] at hs
    subst hs
    exact ⟨q, hq, hp, ht⟩
  · rintro ⟨q, hq, hp, ht⟩
    exact ⟨q, ⟨⟨s, hq⟩, hp, ht⟩, by simp [speciesAt, hq, species]⟩

@[simp] theorem m3_nil (T : GTree S) : T.m3 [] = ∅ := by
  simp [m3]

theorem m3_node_false (spec : Bool) (l r : GTree S) (p : List Bool) :
    (node spec l r).m3 (false :: p) = (if spec then r.species else ∅) ∪ l.m3 p := by
  cases spec <;>
    simp [m3, leafPositions, filter_union, filter_image, union_biUnion, image_biUnion, lcp,
      biUnion_leafPositions_speciesAt, union_comm]

theorem m3_node_true (spec : Bool) (l r : GTree S) (p : List Bool) :
    (node spec l r).m3 (true :: p) = (if spec then l.species else ∅) ∪ r.m3 p := by
  cases spec <;>
    simp [m3, leafPositions, filter_union, filter_image, union_biUnion, image_biUnion, lcp,
      biUnion_leafPositions_speciesAt]

end GTree

open GTree

variable {S : Type*} [DecidableEq S]

/-! ### Colorings and the score `w_pro` -/

/-- The number of species of `M` colored `j` by the coloring `col`: `|M ∩ P_j|` for the
tripartition `P₀|P₁|P₂` of the species tree that `col` describes. A species `s` with
`col s = none` is not colored (it is not yet on the species tree). -/
def cnt (col : S → Option (Fin 3)) (M : Finset S) (j : Fin 3) : ℕ :=
  (M.filter (col · = some j)).card

/-- Formula (3) of Lemma 2 of Zhang et al. (2020): `QI_pro(P, M_w)` for `M_w = M₁|M₂|M₃` and
`I_ij = |M_i ∩ P_j|`, given by `I₁ j`, `I₂ j`, `I₃ j`. The triples `(i, j, k) ∈ B₃` are
`(σ 0, σ 1, σ 2)` for the permutations `σ` of the colors. -/
def qiPro (I₁ I₂ I₃ : Fin 3 → ℕ) : ℚ :=
  (∑ σ ∈ (univ : Finset (Equiv.Perm (Fin 3))).filter (fun σ => σ 1 < σ 2),
      ((I₁ (σ 0)).choose 2 * I₂ (σ 1) * I₂ (σ 2) : ℚ)) +
    ∑ σ : Equiv.Perm (Fin 3),
      (I₁ (σ 0) * I₂ (σ 1) * I₃ (σ 2) * ((I₁ (σ 0) : ℚ) + I₂ (σ 1) - 2)) / 2

/-- The sum of Lemma 4 of Zhang et al. (2020) over the internal nodes of a gene tree, with the set
`M₃` of the root of the tree given: `QI_pro` of each speciation node, whose left child gives `M₁`
and right child `M₂`. Below a speciation node, `M₃` of the left child gains the species of the
right child and `M₃` of the right child the species of the left child; below a duplication node it
is unchanged. -/
def wproAux (col : S → Option (Fin 3)) : GTree S → Finset S → ℚ
  | leaf _, _ => 0
  | node spec l r, M₃ =>
      (if spec then qiPro (cnt col l.species) (cnt col r.species) (cnt col M₃) else 0) +
        wproAux col l (if spec then M₃ ∪ r.species else M₃) +
        wproAux col r (if spec then M₃ ∪ l.species else M₃)

/-- `w_pro(P)` of Lemma 4 of Zhang et al. (2020) for one gene tree `T` and the tripartition `P`
described by the coloring `col`: the sum of `QI_pro(P, M_w)` over the speciation nodes `w`. -/
def wpro (col : S → Option (Fin 3)) (T : GTree S) : ℚ :=
  wproAux col T ∅

/-- The recursion of `wproAux` passes down the set `M₃` of Lemma 2. -/
theorem wproAux_eq_sum_specPositions (col : S → Option (Fin 3)) (T : GTree S) (M : Finset S) :
    wproAux col T M = ∑ p ∈ T.specPositions,
      qiPro (cnt col (T.speciesAt (p ++ [false]))) (cnt col (T.speciesAt (p ++ [true])))
        (cnt col (M ∪ T.m3 p)) := by
  induction T generalizing M with
  | leaf s => simp [wproAux, specPositions]
  | node spec l r ihl ihr =>
    have hd : Disjoint (l.specPositions.image (List.cons false))
        (r.specPositions.image (List.cons true)) := by
      rw [disjoint_left]
      simp
    rw [specPositions, sum_union, sum_union hd, sum_image (by simp), sum_image (by simp),
      wproAux, ihl, ihr]
    · cases spec <;>
        simp [m3_node_false, m3_node_true, union_assoc, add_assoc]
    · cases spec <;> simp

/-- `w_pro` is the sum over the positions `p` of the speciation nodes `w` of `QI_pro(P, M_w)`,
with `M₁` and `M₂` the species of the left and right children of `w` and `M₃` the set of Lemma 2
of Zhang et al. (2020). -/
theorem wpro_eq_sum_specPositions (col : S → Option (Fin 3)) (T : GTree S) :
    wpro col T = ∑ p ∈ T.specPositions,
      qiPro (cnt col (T.speciesAt (p ++ [false]))) (cnt col (T.speciesAt (p ++ [true])))
        (cnt col (T.m3 p)) := by
  simp [wpro, wproAux_eq_sum_specPositions]

/-! ### Counting species by color -/

omit [DecidableEq S] in
@[simp] theorem cnt_empty (col : S → Option (Fin 3)) (j : Fin 3) : cnt col ∅ j = 0 := by
  simp [cnt]

omit [DecidableEq S] in
theorem cnt_singleton (col : S → Option (Fin 3)) (s : S) (j : Fin 3) :
    cnt col {s} j = if col s = some j then 1 else 0 := by
  simp only [cnt, filter_singleton]
  split_ifs <;> simp

theorem cnt_union (col : S → Option (Fin 3)) {A B : Finset S} (h : Disjoint A B) (j : Fin 3) :
    cnt col (A ∪ B) j = cnt col A j + cnt col B j := by
  simp only [cnt, filter_union]
  exact card_union_of_disjoint (disjoint_filter_filter h)

omit [DecidableEq S] in
theorem cnt_congr {col col' : S → Option (Fin 3)} {M : Finset S}
    (h : ∀ s ∈ M, col' s = col s) : cnt col' M = cnt col M := by
  funext j
  simp only [cnt]
  congr 1
  exact filter_congr fun s hs => by rw [h s hs]

/-- When only the species `i ∈ M` changes color, the count of each color in `M` loses one for the
old color of `i` and gains one for its new color. -/
theorem cnt_recolor {col col' : S → Option (Fin 3)} {i : S} (h : ∀ s, s ≠ i → col' s = col s)
    {M : Finset S} (hi : i ∈ M) (j : Fin 3) :
    cnt col' M j = cnt col M j - (if col i = some j then 1 else 0) +
      (if col' i = some j then 1 else 0) := by
  have key : ∀ c : S → Option (Fin 3),
      cnt c M j = cnt c (M.erase i) j + if c i = some j then 1 else 0 := by
    intro c
    conv_lhs => rw [← insert_erase hi]
    simp only [cnt, filter_insert]
    split_ifs
    · rw [card_insert_of_notMem (by simp)]
    · rfl
  rw [key col', key col, cnt_congr fun s hs => h s (ne_of_mem_erase hs)]
  omega

/-! ### The counters of Algorithm S1 -/

/-- Line 9 of Algorithm S1: the counter `w*_X` of a speciation node with children `u` and `v`,
from their counters `u_X = ux X`, `u*_X = us X`, `v_X = vx X`, `v*_X = vs X`, for the rotation
`(X, Y, Z) = (j, j + 1, j + 2)` of the colors:
`w*_X = u*_X + v*_X + C(u_Y, 2) v_Z + C(v_Y, 2) u_Z + C(u_Z, 2) v_Y + C(v_Z, 2) u_Y`. -/
def line9 (ux us vx vs : Fin 3 → ℕ) (j : Fin 3) : ℕ :=
  us j + vs j + (ux (j + 1)).choose 2 * vx (j + 2) + (vx (j + 1)).choose 2 * ux (j + 2) +
    (ux (j + 2)).choose 2 * vx (j + 1) + (vx (j + 2)).choose 2 * ux (j + 1)

/-- A rule for the counter `w_Q` of a speciation node from the counters `u_X`, `u*_X`, `v_X`,
`v*_X` of its left child `u` and its right child `v`, given as functions of the color `X`. -/
abbrev QRule : Type := (Fin 3 → ℕ) → (Fin 3 → ℕ) → (Fin 3 → ℕ) → (Fin 3 → ℕ) → ℕ

/-- Line 7 of Algorithm S1 as printed, after `w_Q ← 0` (line 5): the sum over the rotations
`(X, Y, Z) = (j, j + 1, j + 2)` of the colors of
`u*_X v_X + v*_X u_X + C(u_X, 2) v_Y v_Z + C(v_X, 2) u_Y u_Z`. -/
def line7 : QRule := fun ux us vx vs =>
  ∑ j : Fin 3, (us j * vx j + vs j * ux j + (ux j).choose 2 * vx (j + 1) * vx (j + 2) +
    (vx j).choose 2 * ux (j + 1) * ux (j + 2))

/-- Line 7 of Algorithm S1 without its last term `C(v_X, 2) u_Y u_Z`: the sum over the rotations
`(X, Y, Z) = (j, j + 1, j + 2)` of `u*_X v_X + v*_X u_X + C(u_X, 2) v_Y v_Z`. -/
def line7Corrected : QRule := fun ux us vx vs =>
  ∑ j : Fin 3, (us j * vx j + vs j * ux j + (ux j).choose 2 * vx (j + 1) * vx (j + 2))

/-- The counters `w_X` of Algorithm S1 at the root of a gene tree, as a function of the color `X`:
at a leaf, `1` if its species is colored `X` and `0` otherwise; at a speciation node,
`u_X + v_X` (line 8); at a duplication node, the number of species colored `X` below it, each
species counted once (lines 14 to 17 change it by one when a species below the node changes
color). -/
def cx (col : S → Option (Fin 3)) : GTree S → Fin 3 → ℕ
  | leaf s => fun j => if col s = some j then 1 else 0
  | node spec l r => if spec then cx col l + cx col r else cnt col (l.species ∪ r.species)

/-- The counters `w*_X` of Algorithm S1 at the root of a gene tree, as a function of the color
`X`: `0` at a leaf, line 9 at a speciation node, and `u*_X + v*_X` (line 20) at a duplication
node. -/
def cstar (col : S → Option (Fin 3)) : GTree S → Fin 3 → ℕ
  | leaf _ => 0
  | node spec l r =>
      if spec then line9 (cx col l) (cstar col l) (cx col r) (cstar col r)
      else cstar col l + cstar col r

/-- The counter `w_Q` that the rule `rule` for line 7 gives a speciation node with left subtree `l`
and right subtree `r`. -/
def qOf (rule : QRule) (col : S → Option (Fin 3)) (l r : GTree S) : ℕ :=
  rule (cx col l) (cstar col l) (cx col r) (cstar col r)

/-- The counter `w_Q` of a speciation node with line 7 as printed. -/
def qPrinted (col : S → Option (Fin 3)) : GTree S → GTree S → ℕ :=
  qOf line7 col

/-- The counter `w_Q` of a speciation node with line 7 without its last term. -/
def qCorrected (col : S → Option (Fin 3)) : GTree S → GTree S → ℕ :=
  qOf line7Corrected col

/-- The last term `C(v_X, 2) u_Y u_Z` of line 7, summed over the rotations
`(X, Y, Z) = (j, j + 1, j + 2)`, for a speciation node with left subtree `l` (the child `u`) and
right subtree `r` (the child `v`). -/
def qExtra (col : S → Option (Fin 3)) (l r : GTree S) : ℕ :=
  ∑ j : Fin 3, (cx col r j).choose 2 * cx col l (j + 1) * cx col l (j + 2)

/-- The global counter `Q` of Algorithm S1: the sum of the counters `w_Q = q l r` of the speciation
nodes, `l` and `r` being the subtrees of the node. -/
def totalQ (q : GTree S → GTree S → ℕ) : GTree S → ℕ
  | leaf _ => 0
  | node spec l r => totalQ q l + totalQ q r + if spec then q l r else 0

/-! ### The global counter is `w_pro` -/

/-- The sum over the permutations of `Fin 3`, written out. -/
theorem sum_perm_fin_three {M : Type*} [AddCommMonoid M] (f : Fin 3 → Fin 3 → Fin 3 → M) :
    ∑ σ : Equiv.Perm (Fin 3), f (σ 0) (σ 1) (σ 2) =
      f 0 1 2 + f 0 2 1 + f 1 0 2 + f 1 2 0 + f 2 0 1 + f 2 1 0 := by
  have h : (univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2,
        Equiv.swap 0 2 * Equiv.swap 1 2, Equiv.swap 0 2} := by decide
  rw [h, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp [Equiv.swap_apply_def, Equiv.Perm.mul_apply, add_assoc]

/-- Formula (3) of Lemma 2 of Zhang et al. (2020) by the rotations `(X, Y, Z) = (j, j + 1, j + 2)`
of the colors: the terms without `M₃` are `C(I_1X, 2) I_2Y I_2Z`, and the coefficient of
`I_3X = |M₃ ∩ P_X|` is the increment of `w*_X` in line 9 of Algorithm S1 (`line9` with
`u* = v* = 0`). -/
theorem qiPro_eq (I₁ I₂ I₃ : Fin 3 → ℕ) :
    qiPro I₁ I₂ I₃ = ∑ j : Fin 3, ((I₁ j).choose 2 * I₂ (j + 1) * I₂ (j + 2) : ℚ) +
      ∑ j : Fin 3, (line9 I₁ 0 I₂ 0 j : ℚ) * I₃ j := by
  have h1 := sum_perm_fin_three (M := ℚ) fun i j k =>
    if j < k then ((I₁ i).choose 2 * I₂ j * I₂ k : ℚ) else 0
  have h2 := sum_perm_fin_three (M := ℚ) fun i j k =>
    (I₁ i * I₂ j * I₃ k * ((I₁ i : ℚ) + I₂ j - 2)) / 2
  rw [qiPro, sum_filter, h1, h2]
  simp [Fin.sum_univ_three, line9, Nat.cast_choose_two]
  ring

/-- On a gene tree whose speciation nodes have children with disjoint species sets, `w_X` counts
the species colored `X` below the node. -/
theorem cx_eq_cnt (col : S → Option (Fin 3)) {T : GTree S} (hT : T.SpeciesDisjoint) :
    cx col T = cnt col T.species := by
  induction T with
  | leaf s =>
    funext j
    simp [cx, species, cnt_singleton]
  | node spec l r ihl ihr =>
    cases spec
    · simp [cx, species]
    · funext j
      simp only [cx, species, ↓reduceIte, Pi.add_apply]
      rw [ihl hT.2.1, ihr hT.2.2, cnt_union col (hT.1 rfl)]

/-- The induction behind `totalQ_qCorrected_eq_wpro`: for a set `M` of species disjoint from those
of the tree, the sum of Lemma 4 with `M₃ = M` at the root is the global counter plus
`Σ_X w*_X |M ∩ P_X|`. -/
theorem wproAux_eq_totalQ (col : S → Option (Fin 3)) {T : GTree S} (hT : T.SpeciesDisjoint)
    {M : Finset S} (hM : Disjoint M T.species) :
    wproAux col T M = totalQ (qCorrected col) T + ∑ j, (cstar col T j : ℚ) * cnt col M j := by
  induction T generalizing M with
  | leaf s => simp [wproAux, totalQ, cstar]
  | node spec l r ihl ihr =>
    obtain ⟨hs, hl, hr⟩ := hT
    rw [species, disjoint_union_right] at hM
    cases spec
    · simp only [wproAux, Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [ihl hl hM.1, ihr hr hM.2]
      simp [totalQ, cstar, sum_add_distrib, add_mul]
      ring
    · have hlr := hs rfl
      simp only [wproAux, ↓reduceIte]
      rw [ihl hl (disjoint_union_left.2 ⟨hM.1, hlr.symm⟩),
        ihr hr (disjoint_union_left.2 ⟨hM.2, hlr⟩), qiPro_eq]
      simp [totalQ, cstar, qCorrected, qOf, line7Corrected, line9, cx_eq_cnt col hl,
        cx_eq_cnt col hr, Fin.sum_univ_three, cnt_union col hM.2, cnt_union col hM.1,
        Nat.cast_choose_two]
      ring

/-- **Algorithm S1** (ASTRAL-Pro 2, Supplementary Material) with line 7 without its last term
`C(v_X, 2) u_Y u_Z`: on a gene tree whose speciation nodes have children with disjoint species sets,
the global counter `Q` is `w_pro` of Lemma 4 of Zhang et al. (2020), for the tripartition given by
the coloring. -/
theorem totalQ_qCorrected_eq_wpro (col : S → Option (Fin 3)) {T : GTree S}
    (hT : T.SpeciesDisjoint) : (totalQ (qCorrected col) T : ℚ) = wpro col T := by
  rw [wpro, wproAux_eq_totalQ col hT (disjoint_empty_left _)]
  simp

/-! ### Line 7 as printed -/

omit [DecidableEq S] in
theorem totalQ_add (q₁ q₂ : GTree S → GTree S → ℕ) (T : GTree S) :
    totalQ (fun l r => q₁ l r + q₂ l r) T = totalQ q₁ T + totalQ q₂ T := by
  induction T with
  | leaf s => rfl
  | node spec l r ihl ihr =>
    cases spec <;> simp only [totalQ, ihl, ihr] <;> simp <;> ring

theorem qPrinted_eq (col : S → Option (Fin 3)) (l r : GTree S) :
    qPrinted col l r = qCorrected col l r + qExtra col l r := by
  simp [qPrinted, qCorrected, qExtra, qOf, line7, line7Corrected, sum_add_distrib]

/-- **Algorithm S1** (ASTRAL-Pro 2, Supplementary Material) with line 7 as printed: the global
counter is the one of line 7 without its last term plus the sum, over the speciation nodes, of
that term `C(v_X, 2) u_Y u_Z` over the rotations. -/
theorem totalQ_qPrinted_eq (col : S → Option (Fin 3)) (T : GTree S) :
    totalQ (qPrinted col) T = totalQ (qCorrected col) T + totalQ (qExtra col) T := by
  rw [← totalQ_add]
  congr
  funext l r
  exact qPrinted_eq col l r

/-- **Algorithm S1** (ASTRAL-Pro 2, Supplementary Material) with line 7 as printed: on a gene tree
whose speciation nodes have children with disjoint species sets, the global counter is `w_pro` of
Lemma 4 of Zhang et al. (2020) plus the sum, over the speciation nodes, of the last term
`C(v_X, 2) u_Y u_Z` of line 7 over the rotations. -/
theorem totalQ_qPrinted_eq_wpro_add (col : S → Option (Fin 3)) {T : GTree S}
    (hT : T.SpeciesDisjoint) :
    (totalQ (qPrinted col) T : ℚ) = wpro col T + totalQ (qExtra col) T := by
  rw [totalQ_qPrinted_eq, Nat.cast_add, totalQ_qCorrected_eq_wpro col hT]

/-! ### A gene tree where line 7 as printed fails -/

/-- The gene tree `((a, b), (c, d))` on the species `a, b, c, d = 0, 1, 2, 3`, whose internal
nodes are all speciation nodes. -/
def exTree : GTree (Fin 4) :=
  .node true (.node true (.leaf 0) (.leaf 1)) (.node true (.leaf 2) (.leaf 3))

/-- The tripartition `{a, b}|{c}|{d}`: `a` and `b` colored `A = 0`, `c` colored `B = 1`, `d`
colored `C = 2`. -/
def colAB : Fin 4 → Option (Fin 3) := ![some 0, some 0, some 1, some 2]

/-- The tripartition `{c, d}|{a}|{b}`: `c` and `d` colored `A = 0`, `a` colored `B = 1`, `b`
colored `C = 2`. -/
def colCD : Fin 4 → Option (Fin 3) := ![some 1, some 2, some 0, some 0]

theorem exTree_speciesDisjoint : exTree.SpeciesDisjoint := by
  simp [exTree, SpeciesDisjoint, species]

theorem exTree_allSpeciation : exTree.AllSpeciation := by
  simp [exTree, AllSpeciation]

theorem totalQ_qPrinted_colCD : totalQ (qPrinted colCD) exTree = 1 := by
  decide

theorem wpro_colCD : wpro colCD exTree = 0 := by
  simp [wpro, wproAux, exTree, species, qiPro_eq, Fin.sum_univ_three, line9, cnt, colCD,
    filter_insert, filter_singleton]

theorem totalQ_qPrinted_colAB : totalQ (qPrinted colAB) exTree = 1 := by
  decide

theorem wpro_colAB : wpro colAB exTree = 1 := by
  simp [wpro, wproAux, exTree, species, qiPro_eq, Fin.sum_univ_three, line9, cnt, colAB,
    filter_insert, filter_singleton]

/-- **Algorithm S1** (ASTRAL-Pro 2, Supplementary Material) with line 7 as printed: there is a gene
tree, whose internal nodes are all speciation nodes with children of disjoint species sets, and a
tripartition for which the global counter `Q` is not `w_pro` of Lemma 4 of Zhang et al. (2020). -/
theorem exists_totalQ_qPrinted_ne_wpro :
    ∃ (T : GTree (Fin 4)) (col : Fin 4 → Option (Fin 3)),
      T.SpeciesDisjoint ∧ T.AllSpeciation ∧ (totalQ (qPrinted col) T : ℚ) ≠ wpro col T :=
  ⟨exTree, colCD, exTree_speciesDisjoint, exTree_allSpeciation, by
    rw [totalQ_qPrinted_colCD, wpro_colCD]
    norm_num⟩

/-- **Algorithm S1** (ASTRAL-Pro 2, Supplementary Material) with line 7 as printed, on the gene
tree `((a, b), (c, d))` and the unrooted species tree `ab|cd`, whose internal nodes give the
tripartitions `{a, b}|{c}|{d}` and `{c, d}|{a}|{b}`: summed over these tripartitions, the global
counters give `2`, while `w_pro` of Lemma 4 of Zhang et al. (2020) gives `1`, which by that lemma
is the quartet score of `ab|cd` for this gene tree. -/
theorem totalQ_qPrinted_colAB_add_colCD :
    totalQ (qPrinted colAB) exTree + totalQ (qPrinted colCD) exTree = 2 ∧
      wpro colAB exTree + wpro colCD exTree = 1 := by
  rw [totalQ_qPrinted_colAB, totalQ_qPrinted_colCD, wpro_colAB, wpro_colCD]
  norm_num

/-! ### Updating the counters when a species changes color -/

/-- A gene family tree whose nodes carry the counters of Algorithm S1: `x` for `w_X`, `star` for
`w*_X` (as functions of the color `X`) and `q` for `w_Q`. A leaf carries `x` only, its other
counters being `0`. -/
inductive ATree (S : Type*) where
  /-- A leaf of the species `s` with its counters `w_X = x X`. -/
  | leaf (s : S) (x : Fin 3 → ℕ)
  /-- An internal node with its tag, its subtrees and its counters `w_X = x X`, `w*_X = star X`
  and `w_Q = q`. -/
  | node (spec : Bool) (l r : ATree S) (x star : Fin 3 → ℕ) (q : ℕ)

namespace ATree

/-- The counters `w_X` of the root. -/
def x : ATree S → Fin 3 → ℕ
  | leaf _ x => x
  | node _ _ _ x _ _ => x

/-- The counters `w*_X` of the root. -/
def star : ATree S → Fin 3 → ℕ
  | leaf _ _ => 0
  | node _ _ _ _ star _ => star

/-- The species of the leaves. -/
def species : ATree S → Finset S
  | leaf s _ => {s}
  | node _ l r _ _ _ => l.species ∪ r.species

/-- The global counter `Q`: the sum of the counters `w_Q` of the speciation nodes, which lines 4
and 10 of Algorithm S1 maintain. -/
def globalQ : ATree S → ℕ
  | leaf _ _ => 0
  | node spec l r _ _ q => l.globalQ + r.globalQ + if spec then q else 0

end ATree

/-- The gene tree `T` with the counters of Algorithm S1 for the coloring `col` at every node, line 7
being given by `rule`; the counter `w_Q` of a duplication node is `0`. -/
def annotate (rule : QRule) (col : S → Option (Fin 3)) : GTree S → ATree S
  | leaf s => .leaf s (cx col (leaf s))
  | node spec l r =>
      .node spec (annotate rule col l) (annotate rule col r) (cx col (node spec l r))
        (cstar col (node spec l r)) (if spec then qOf rule col l r else 0)

/-- Lines 15 to 17 of Algorithm S1, at a node with a leaf of the recolored species below it: the
counter of the old color `Y` loses one (when `Y` is a color) and the counter of the new color `X`
gains one. -/
def shift (Y X : Option (Fin 3)) (x : Fin 3 → ℕ) (j : Fin 3) : ℕ :=
  x j - (if Y = some j then 1 else 0) + (if X = some j then 1 else 0)

/-- The update of the counters of Algorithm S1 when the species `i` changes color from `Y` to `X`
(`UpdateCounters(i, G, Y, X)`), line 7 being given by `rule`. Bottom-up, every node whose subtree
contains a leaf of `i` gets new counters, and the other nodes keep theirs. A leaf of `i` and a
duplication node above it change `w_X` by lines 15 to 17, and a duplication node takes
`w*_X = u*_X + v*_X` from its updated children (line 20); a speciation node above a leaf of `i`
recomputes `w_X`, `w*_X` and `w_Q` from its updated children by lines 7 to 9 (`RecursiveUpdate`). -/
def recolor (rule : QRule) (Y X : Option (Fin 3)) (i : S) : ATree S → ATree S
  | .leaf s x => if s = i then .leaf s (shift Y X x) else .leaf s x
  | .node spec l r x star q =>
      if i ∈ l.species ∪ r.species then
        let u := recolor rule Y X i l
        let v := recolor rule Y X i r
        if spec then
          .node spec u v (u.x + v.x) (line9 u.x u.star v.x v.star) (rule u.x u.star v.x v.star)
        else .node spec u v (shift Y X x) (u.star + v.star) q
      else .node spec l r x star q

@[simp] theorem annotate_x (rule : QRule) (col : S → Option (Fin 3)) (T : GTree S) :
    (annotate rule col T).x = cx col T := by
  cases T <;> rfl

@[simp] theorem annotate_star (rule : QRule) (col : S → Option (Fin 3)) (T : GTree S) :
    (annotate rule col T).star = cstar col T := by
  cases T <;> rfl

@[simp] theorem annotate_species (rule : QRule) (col : S → Option (Fin 3)) (T : GTree S) :
    (annotate rule col T).species = T.species := by
  induction T with
  | leaf s => rfl
  | node spec l r ihl ihr => simp [annotate, ATree.species, species, ihl, ihr]

/-- The global counter of the annotated tree is `totalQ`. -/
theorem globalQ_annotate (rule : QRule) (col : S → Option (Fin 3)) (T : GTree S) :
    (annotate rule col T).globalQ = totalQ (qOf rule col) T := by
  induction T with
  | leaf s => rfl
  | node spec l r ihl ihr => cases spec <;> simp [annotate, ATree.globalQ, totalQ, ihl, ihr]

theorem cx_congr {col col' : S → Option (Fin 3)} {T : GTree S}
    (h : ∀ s ∈ T.species, col' s = col s) : cx col' T = cx col T := by
  induction T with
  | leaf s => simp [cx, h s (by simp [species])]
  | node spec l r ihl ihr =>
    have hl : ∀ s ∈ l.species, col' s = col s := fun s hs => h s (by simp [species, hs])
    have hr : ∀ s ∈ r.species, col' s = col s := fun s hs => h s (by simp [species, hs])
    cases spec
    · exact cnt_congr h
    · simp [cx, ihl hl, ihr hr]

theorem cstar_congr {col col' : S → Option (Fin 3)} {T : GTree S}
    (h : ∀ s ∈ T.species, col' s = col s) : cstar col' T = cstar col T := by
  induction T with
  | leaf s => rfl
  | node spec l r ihl ihr =>
    have hl : ∀ s ∈ l.species, col' s = col s := fun s hs => h s (by simp [species, hs])
    have hr : ∀ s ∈ r.species, col' s = col s := fun s hs => h s (by simp [species, hs])
    simp [cstar, ihl hl, ihr hr, cx_congr hl, cx_congr hr]

theorem annotate_congr (rule : QRule) {col col' : S → Option (Fin 3)} {T : GTree S}
    (h : ∀ s ∈ T.species, col' s = col s) : annotate rule col' T = annotate rule col T := by
  induction T with
  | leaf s => simp [annotate, cx_congr h]
  | node spec l r ihl ihr =>
    have hl : ∀ s ∈ l.species, col' s = col s := fun s hs => h s (by simp [species, hs])
    have hr : ∀ s ∈ r.species, col' s = col s := fun s hs => h s (by simp [species, hs])
    simp [annotate, ihl hl, ihr hr, cx_congr h, cstar_congr h, qOf, cx_congr hl, cx_congr hr,
      cstar_congr hl, cstar_congr hr]

/-- Locality: the counters at the nodes of a subtree without the species `i` do not depend on the
color of `i`. -/
theorem annotate_of_notMem (rule : QRule) {col col' : S → Option (Fin 3)} {i : S}
    (h : ∀ s, s ≠ i → col' s = col s) {T : GTree S} (hi : i ∉ T.species) :
    annotate rule col' T = annotate rule col T :=
  annotate_congr rule fun s hs => h s (by rintro rfl; exact hi hs)

/-- **Algorithm S1** (ASTRAL-Pro 2, Supplementary Material), `UpdateCounters`: when the species `i`
changes color from `col i` to `col' i`, the other colors being kept, updating the counters of the
nodes whose subtree contains a leaf of `i` gives the counters of the new coloring at every node.
This holds for any rule for line 7, as printed (`line7`) or without its last term
(`line7Corrected`). -/
theorem recolor_annotate (rule : QRule) {col col' : S → Option (Fin 3)} {i : S}
    (h : ∀ s, s ≠ i → col' s = col s) (T : GTree S) :
    recolor rule (col i) (col' i) i (annotate rule col T) = annotate rule col' T := by
  induction T with
  | leaf s =>
    by_cases hs : s = i
    · subst hs
      simp only [annotate, recolor, ↓reduceIte, ATree.leaf.injEq, true_and]
      funext j
      simp only [shift, cx]
      split_ifs <;> omega
    · simp [annotate, recolor, hs, cx, h s hs]
  | node spec l r ihl ihr =>
    by_cases hi : i ∈ l.species ∪ r.species
    · cases spec
      · simp only [annotate, recolor, annotate_species, hi, ↓reduceIte, ihl, ihr,
          Bool.false_eq_true, ATree.node.injEq, true_and, and_true]
        refine ⟨funext fun j => ?_, by simp [cstar]⟩
        simp only [shift, cx, Bool.false_eq_true, ↓reduceIte]
        rw [cnt_recolor h hi]
      · simp [annotate, recolor, hi, ihl, ihr, cx, cstar, qOf]
    · rw [annotate_of_notMem rule h (show i ∉ (node spec l r).species from hi)]
      cases spec <;> simp only [annotate, recolor, annotate_species, hi, ↓reduceIte]

/-- **Algorithm S1** (ASTRAL-Pro 2, Supplementary Material): after `UpdateCounters` for the species
`i` changing color from `col i` to `col' i`, the global counter `Q` is `totalQ` for the new
coloring, for any rule for line 7. -/
theorem globalQ_recolor_annotate (rule : QRule) {col col' : S → Option (Fin 3)} {i : S}
    (h : ∀ s, s ≠ i → col' s = col s) (T : GTree S) :
    (recolor rule (col i) (col' i) i (annotate rule col T)).globalQ = totalQ (qOf rule col') T := by
  rw [recolor_annotate rule h, globalQ_annotate]

/-- **Algorithm S1** (ASTRAL-Pro 2, Supplementary Material) with line 7 without its last term
`C(v_X, 2) u_Y u_Z`: on a gene tree whose speciation nodes have children with disjoint species
sets, after `UpdateCounters` for the species `i` changing color from `col i` to `col' i`, the global
counter `Q` is `w_pro` of Lemma 4 of Zhang et al. (2020) for the new tripartition. -/
theorem globalQ_recolor_eq_wpro {col col' : S → Option (Fin 3)} {i : S}
    (h : ∀ s, s ≠ i → col' s = col s) {T : GTree S} (hT : T.SpeciesDisjoint) :
    ((recolor line7Corrected (col i) (col' i) i (annotate line7Corrected col T)).globalQ : ℚ) =
      wpro col' T := by
  rw [globalQ_recolor_annotate line7Corrected h, ← totalQ_qCorrected_eq_wpro col' hT]
  rfl

end AstralPro2
