module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Tactic.Ring

/-!
# ASTRAL-Pro: the score `w_pro` of a tripartition (Lemmas 2 and 4)

After C. Zhang, C. Scornavacca, E. K. Molloy, S. Mirarab, *ASTRAL-Pro: quartet-based species-tree
inference despite paralogy*, Mol. Biol. Evol. 37 (2020), 3292-3307, Lemmas 2 and 4. For a
speciation node `w` of a gene tree with left child `w₁` and right child `w₂`, `M₁ = α_G(w₁)`,
`M₂ = α_G(w₂)`, `M₃ = {α_G(z) : z ∈ 𝓛_G \ 𝓛_G(w), LCA of w and z is tagged as speciation}`, and
`I_ij = |M_i ∩ P_j|` for a tripartition `P = P₁|P₂|P₃` of the species, Lemma 2 counts the classes of
speciation-driven quartets anchored at `w` and mapped to `P`:

`QI_pro(P, M_w) = Σ_{(i,j,k) ∈ B₃, j<k} C(I_1i, 2) I_2j I_2k`
`  + Σ_{(i,j,k) ∈ B₃} I_1i I_2j I_3k (I_1i + I_2j − 2) / 2`,

and Lemma 4 defines `w_pro(P) = Σ_G Σ_{w ∈ I(G)} QI_pro(P, M_w) × 1_speciation(w)`. ASTRAL-Pro 2's
Algorithm S1 computes `w_pro` with counters (`AstralPro2.Score.Counters`).

Lemma 2 needs the left and right child of each node, so the gene trees here are ordered rooted
binary trees whose leaves are labelled by species (`GTree`). A tripartition is given by a coloring
of the species with three colors, the species not yet on the species tree being uncolored.

* `GTree`, `GTree.species`, `GTree.SpeciesDisjoint`, `GTree.AllSpeciation`: the gene trees, the
  species below a node, and the property of ASTRAL-Pro's tagging that the children of a speciation
  node have disjoint species sets.
* `GTree.m3`: the set `M₃` of a node, through the lowest common ancestors of the positions of the
  nodes (`lcp`).
* `cnt`, `qiPro`, `wpro`: the counts `I_ij`, formula (3), and Lemma 4's sum for one gene tree;
  `wpro_eq_sum_specPositions`: that sum, computed with `M₃` passed down the tree, is the sum over
  the speciation nodes of `QI_pro` with `M₃` as Lemma 2 defines it.

Lemma 4 also states that `w_pro` summed over the tripartitions of a species tree is its per-locus
quartet score. That result is not used here.
-/

@[expose] public section

open Finset

namespace External.Zhang2020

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

end External.Zhang2020
