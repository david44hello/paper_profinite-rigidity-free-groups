-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.HNNExtension
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Definitions

Definitions used in the statements of *Absolute profinite rigidity of free groups*.

* `SameFiniteQuotients G H`: the finite groups occurring as quotients of `G` are exactly those
  occurring as quotients of `H`. Every finite group is isomorphic to one in `Type`, so testing
  the quotients in `Type` loses nothing.
* `ResiduallyP p G`: every nontrivial element survives in some finite `p`-group quotient.
* `IsFreeFactor A`: `A` is a free factor of `V`, i.e. `V` is the free product of `A` and a
  complementary subgroup, via the natural map.
* `bassSerreGraph φ`: the Bass–Serre tree of the HNN extension `HNNExtension V A B φ`, with
  vertices the cosets `g V` and an edge from `g V` to `g t⁻¹ V` for each `g` (the edge `g A`).
* `Acylindrical φ`: pointwise stabilizers of all sufficiently long segments of the Bass–Serre
  tree are trivial. In a tree the segment between two vertices is unique, so its pointwise
  stabilizer is the intersection of the stabilizers `g V g⁻¹` and `h V h⁻¹` of its endpoints.
* `crossedHoms ρ`: crossed homomorphisms `c (g h) = c g + ρ g (c h)` (left action), and
  `principalCrossedHoms ρ`: those of the form `g ↦ ρ g m - m`.
-/

@[expose] public section

namespace PRF

universe u v w

/-- The finite groups occurring as quotients of `G` are exactly those occurring as quotients of
`H`. -/
def SameFiniteQuotients (G : Type u) (H : Type v) [Group G] [Group H] : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q],
    (∃ f : G →* Q, Function.Surjective f) ↔ (∃ f : H →* Q, Function.Surjective f)

/-- `G` is residually `p`: every nontrivial element has nontrivial image in some finite
`p`-group quotient. -/
def ResiduallyP (p : ℕ) (G : Type u) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ (Q : Type) (_ : Group Q) (_ : Finite Q), IsPGroup p Q ∧
    ∃ f : G →* Q, f g ≠ 1

/-- `A` is a free factor of `V`: for some subgroup `C`, the natural map from the free product
`A ∗ C` to `V` is an isomorphism. -/
def IsFreeFactor {V : Type u} [Group V] (A : Subgroup V) : Prop :=
  ∃ C : Subgroup V, Function.Bijective (Monoid.Coprod.lift A.subtype C.subtype)

section BassSerre

variable {V : Type u} [Group V] {A B : Subgroup V}

/-- The vertex group `V` inside the HNN extension. -/
abbrev vertexGroup (φ : A ≃* B) : Subgroup (HNNExtension V A B φ) :=
  (HNNExtension.of : V →* HNNExtension V A B φ).range

/-- The Bass–Serre tree of `HNNExtension V A B φ` (stable letter `t`, with `t a t⁻¹ = φ a`).
Vertices are the left cosets `g V`; for each `g` the edge `g A` joins `g V` and `g t⁻¹ V`. -/
def bassSerreGraph (φ : A ≃* B) : SimpleGraph (HNNExtension V A B φ ⧸ vertexGroup φ) :=
  SimpleGraph.fromRel fun x y => ∃ g : HNNExtension V A B φ,
    x = (g : HNNExtension V A B φ ⧸ vertexGroup φ) ∧
      y = ((g * HNNExtension.t⁻¹ : HNNExtension V A B φ) : HNNExtension V A B φ ⧸ vertexGroup φ)

/-- Pointwise stabilizers of all sufficiently long segments of the Bass–Serre tree are trivial:
for some `L`, any two vertices `g V`, `h V` at distance at least `L` have
`g V g⁻¹ ⊓ h V h⁻¹ = ⊥`. -/
def Acylindrical (φ : A ≃* B) : Prop :=
  ∃ L : ℕ, ∀ g h : HNNExtension V A B φ,
    L ≤ (bassSerreGraph φ).dist (g : HNNExtension V A B φ ⧸ vertexGroup φ)
        (h : HNNExtension V A B φ ⧸ vertexGroup φ) →
      (vertexGroup φ).map (MulAut.conj g).toMonoidHom ⊓
        (vertexGroup φ).map (MulAut.conj h).toMonoidHom = ⊥

end BassSerre

section Crossed

variable {k : Type u} {G : Type v} {M : Type w} [CommRing k] [Group G] [AddCommGroup M]
  [Module k M]

/-- Crossed homomorphisms `c : G → M` for the left action `ρ`: `c (g * h) = c g + ρ g (c h)`. -/
def crossedHoms (ρ : Representation k G M) : Submodule k (G → M) where
  carrier := {c | ∀ g h : G, c (g * h) = c g + ρ g (c h)}
  add_mem' := by
    intro c d hc hd g h
    simp only [Pi.add_apply, hc g h, hd g h, map_add]
    abel
  zero_mem' := by
    intro g h
    simp
  smul_mem' := by
    intro a c hc g h
    simp only [Pi.smul_apply, hc g h, smul_add, map_smul]

/-- Principal crossed homomorphisms `g ↦ ρ g m - m`. -/
def principalCrossedHoms (ρ : Representation k G M) : Submodule k (G → M) :=
  LinearMap.range (LinearMap.pi fun g : G => ρ g - LinearMap.id)

end Crossed

/-- The statement of Theorem B, as a proposition. The assembled proof of Theorem A derives it
from the joint conclusion of Propositions 7.1 and 8.1 (`sec9_finite_detection`). -/
def TheoremBStatement : Prop :=
  ∀ (n : ℕ) (A B : Subgroup (FreeGroup (Fin n))) (φ : A ≃* B),
    IsFreeFactor A → IsFreeFactor B → Acylindrical φ →
    ¬ IsFreeGroup (HNNExtension (FreeGroup (Fin n)) A B φ) →
    ∀ (p : ℕ) [Fact p.Prime], ∃ M : Rep (ZMod p) (HNNExtension (FreeGroup (Fin n)) A B φ),
      Module.Finite (ZMod p) M ∧ Nontrivial (groupCohomology M 2)

end PRF
