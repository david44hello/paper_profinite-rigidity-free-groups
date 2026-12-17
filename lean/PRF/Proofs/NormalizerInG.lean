-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PRF.Defs
public import PRF.Proofs.FiniteCoefficients
public import PRF.Proofs.Index
public import Mathlib.GroupTheory.Schreier
public import Mathlib.GroupTheory.Index

/-!
# Lemma 5.1 for a finite-index subgroup of `G`

`G` is finitely generated, has the same finite quotients as `F_r` (`r ≥ 2`) and is residually
`2`; `H` has finite index in `G`. We apply `lemma_5_1_proof` to `H`:

* `H` is finitely generated (Schreier's lemma);
* a finite-index subgroup `U` of `H` maps isomorphically onto `U.map H.subtype`, which has finite
  index in `G`, so by (1) it has the same finite quotients as a free group;
* `H` is residually `2` by restricting the separating maps of `G`.
-/

@[expose] public section

namespace PRF

universe u v

/-- `SameFiniteQuotients` is invariant under an isomorphism in the first argument. -/
private theorem sameFiniteQuotients_of_mulEquiv {A B : Type u} [Group A] [Group B]
    {X : Type v} [Group X] (e : A ≃* B) (h : SameFiniteQuotients B X) :
    SameFiniteQuotients A X := by
  intro Q _ _
  rw [← h Q]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.comp e.symm.toMonoidHom, hf.comp e.symm.surjective⟩
  · rintro ⟨f, hf⟩
    exact ⟨f.comp e.toMonoidHom, hf.comp e.surjective⟩

/-- A subgroup of finite index in a finite-index subgroup `H` of `G` has finite index in `G`. -/
private theorem finiteIndex_map_subtype {G : Type u} [Group G] (H : Subgroup G) [H.FiniteIndex]
    (U : Subgroup H) [U.FiniteIndex] : (U.map H.subtype).FiniteIndex :=
  ⟨by
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩

/-- Residually `p` passes to subgroups. -/
private theorem residuallyP_subgroup {G : Type u} [Group G] {p : ℕ} (hres : ResiduallyP p G)
    (H : Subgroup G) : ResiduallyP p H := by
  intro x hx
  have hx' : (x : G) ≠ 1 := by
    intro h1
    exact hx (Subtype.ext h1)
  obtain ⟨Q, inst, fin, hp, f, hf⟩ := hres x hx'
  exact ⟨Q, inst, fin, hp, f.comp H.subtype, hf⟩

theorem lemma_5_1_in_G_proof {G : Type u} [Group G] [Group.FG G] {r : ℕ} (hr : 2 ≤ r)
    (h : SameFiniteQuotients G (FreeGroup (Fin r))) (hres : ResiduallyP 2 G)
    (H : Subgroup G) [H.FiniteIndex] (χ : H →* Multiplicative ℤ)
    (C : Subgroup H) (hC : C.FG) (hne : C ≠ ⊥) (hCN : C ≤ χ.ker)
    (v : H) (hv : v ∈ Subgroup.normalizer (C : Set H)) : χ v = 1 := by
  have hfq : ∀ U : Subgroup H, U.FiniteIndex →
      ∃ a : ℕ, SameFiniteQuotients U (FreeGroup (Fin a)) := by
    intro U hU
    have := finiteIndex_map_subtype H U
    exact ⟨1 + (U.map H.subtype).index * (r - 1),
      sameFiniteQuotients_of_mulEquiv (U.equivMapOfInjective H.subtype H.subtype_injective)
        (eq1_subgroup_quotients_proof hr h (U.map H.subtype))⟩
  exact lemma_5_1_proof hfq (residuallyP_subgroup hres H) χ C hC hne hCN v hv

end PRF
