-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PRF.Defs
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Finite.Perm

/-!
# Separation of words by finite permutations

For a given word it suffices to follow its path from the identity in the
regular action. Extend each partially prescribed generator to a permutation
of the finite set visited. A second argument with simultaneous finite images
shows that the given surjection from a free group is injective.
-/

@[expose] public section
namespace PRF
universe u

open Function

section Separation
variable {ι : Type*}

private theorem partial_translation (T : Finset (FreeGroup ι)) (a : ι) :
    ∃ σ : Equiv.Perm T, ∀ y : T, FreeGroup.of a * y.val ∈ T →
      (σ y).val = FreeGroup.of a * y.val := by
  let D := {y : T // FreeGroup.of a * y.val ∈ T}
  let f : D → T := fun y => y.val
  let g : D → T := fun y => ⟨FreeGroup.of a * y.val.val, y.property⟩
  have hg : Injective g := by
    intro y z h
    exact Subtype.ext (Subtype.ext (mul_left_cancel (congrArg Subtype.val h)))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g Subtype.val_injective hg
  exact ⟨σ, fun y hy => congrArg Subtype.val (hσ ⟨y, hy⟩)⟩

private theorem trace_word (w z : FreeGroup ι) :
    ∃ S : Finset (FreeGroup ι), z ∈ S ∧
      ∀ (T : Finset (FreeGroup ι)), S ⊆ T → ∀ σ : ι → Equiv.Perm T,
        (∀ a (y : T), FreeGroup.of a * y.val ∈ T → (σ a y).val = FreeGroup.of a * y.val) →
        ∀ y : T, y.val = z → (FreeGroup.lift σ w y).val = w * z := by
  classical
  induction w using FreeGroup.induction_on generalizing z with
  | one =>
    refine ⟨{z}, by simp, ?_⟩
    intro T _ σ _ y hy
    rw [map_one, one_mul]
    exact hy
  | of a =>
    refine ⟨{z, FreeGroup.of a * z}, by simp, ?_⟩
    intro T ht σ hσ y hy
    rw [FreeGroup.lift_apply_of, ← hy]
    exact hσ a y (ht (by simp [hy]))
  | inv_of a _ =>
    refine ⟨{z, (FreeGroup.of a)⁻¹ * z}, by simp, ?_⟩
    intro T ht σ hσ y hy
    let v : T := ⟨(FreeGroup.of a)⁻¹ * z, ht (by simp)⟩
    have hv : σ a v = y := by
      apply Subtype.ext
      rw [hσ a v (by simp [v, ← hy]), hy]
      exact mul_inv_cancel_left _ _
    rw [map_inv, FreeGroup.lift_apply_of, ← hv]
    change ((σ a).symm (σ a v)).val = _
    rw [Equiv.symm_apply_apply]
  | mul u v ihu ihv =>
    obtain ⟨Sv, hv, ev⟩ := ihv z
    obtain ⟨Su, _, eu⟩ := ihu (v * z)
    refine ⟨Sv ∪ Su, Finset.mem_union_left _ hv, ?_⟩
    intro T ht σ hσ y hy
    rw [map_mul, mul_assoc]
    exact eu T (Finset.union_subset_iff.mp ht).2 σ hσ _
      (ev T (Finset.union_subset_iff.mp ht).1 σ hσ y hy)

/-- The left regular action on a single word path can be reproduced
inside a finite permutation group. -/
theorem separate_free_word (w : FreeGroup ι) (hw : w ≠ 1) :
    ∃ T : Finset (FreeGroup ι), ∃ f : FreeGroup ι →* Equiv.Perm T, f w ≠ 1 := by
  obtain ⟨T, h1, hT⟩ := trace_word w 1
  choose σ hσ using partial_translation T
  refine ⟨T, FreeGroup.lift σ, fun he => hw ?_⟩
  have hx := hT T (Finset.Subset.refl _) σ hσ ⟨1, h1⟩ rfl
  rw [he, mul_one] at hx
  exact hx.symm

/-- Free groups are residually finite, including those of infinite rank. -/
theorem free_group_residually_finite (ι : Type u) : Group.ResiduallyFinite (FreeGroup ι) := by
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom.{u}
  intro w hw
  obtain ⟨T, f, hf⟩ := separate_free_word w hw
  exact ⟨Equiv.Perm T, inferInstance, inferInstance, f, hf⟩

end Separation

/-- Precomposition with the given surjection realizes every map of the
free group to a finite group: it induces an injection of the finite set of
all such maps into itself after transferring their joint image. -/
private theorem factor_finite {G : Type u} [Group G] {r : ℕ}
    (π : FreeGroup (Fin r) →* G) (hπ : Surjective π)
    (same : SameFiniteQuotients G (FreeGroup (Fin r)))
    {Q : Type} [Group Q] [Finite Q] (f : FreeGroup (Fin r) →* Q) :
    ∃ g : G →* Q, g.comp π = f := by
  let F := FreeGroup (Fin r)
  have : Finite (F →* Q) := Finite.of_equiv _ FreeGroup.lift
  let e : F →* ((F →* Q) → Q) := MonoidHom.pi fun p => p
  obtain ⟨q, hq⟩ := (same e.range).mpr ⟨e.rangeRestrict, e.rangeRestrict_surjective⟩
  let T (p : F →* Q) := (Pi.evalMonoidHom (fun _ : F →* Q => Q) p).comp
    (e.range.subtype.comp q)
  have hi : Injective (fun p => (T p).comp π) := by
    intro p p' he
    apply DFunLike.ext
    intro x
    obtain ⟨y, hy⟩ := hq (e.rangeRestrict x)
    have h := DFunLike.congr_fun ((MonoidHom.cancel_right hπ).mp he) y
    change (q y).val p = (q y).val p' at h
    rw [hy] at h
    exact h
  obtain ⟨p, hp⟩ := Finite.surjective_of_injective hi f
  exact ⟨T p, hp⟩

/-- The case of a generating tuple of size equal to the free rank. -/
theorem sec2_s_zero_proof {G : Type u} [Group G] {r : ℕ} (x : Fin r → G)
    (hx : Subgroup.closure (Set.range x) = ⊤) (h : SameFiniteQuotients G (FreeGroup (Fin r))) :
    Function.Bijective (FreeGroup.lift x) := by
  have hπ := (FreeGroup.lift_surjective_iff_closure_range_eq_top).mpr hx
  refine ⟨?_, hπ⟩
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hne
  obtain ⟨T, f, hf⟩ := separate_free_word w hne
  obtain ⟨g, hg⟩ := factor_finite (FreeGroup.lift x) hπ h f
  exact hf (by rw [← hg, MonoidHom.comp_apply, hw, map_one])

end PRF
