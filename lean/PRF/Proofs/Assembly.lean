-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PRF.Defs
public import PRF.Proofs.Rank
public import PRF.Proofs.Index
public import PRF.Proofs.SmallRank
public import PRF.Proofs.Vanishing
public import PRF.Proofs.Detection
public import Mathlib.GroupTheory.Schreier
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Assembly of the proof of Theorem A

Wires the proved results into `thmA_of_inputs`: for rank `r ≥ 2`, (1) (`eq1_subgroup_quotients`)
transported to the HNN extension and the vanishing `H²(W, M) = 0` from the HNN presentation give
the `H²` part of the input of `thmA_of_inputs_core`; ranks `0, 1` are handled separately.
-/

@[expose] public section

namespace PRF

universe u v w

private theorem sameFiniteQuotients_congr_left {A A' : Type*} {B : Type*} [Group A] [Group A']
    [Group B] (e : A ≃* A') (h : SameFiniteQuotients A B) : SameFiniteQuotients A' B := by
  intro Q _ _
  rw [← h Q]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.comp e.toMonoidHom, hf.comp e.surjective⟩
  · rintro ⟨f, hf⟩
    exact ⟨f.comp e.symm.toMonoidHom, hf.comp e.symm.surjective⟩

private theorem sameFiniteQuotients_congr_right {A : Type*} {B B' : Type*} [Group A] [Group B]
    [Group B'] (e : B ≃* B') (h : SameFiniteQuotients A B) : SameFiniteQuotients A B' := by
  intro Q _ _
  rw [h Q]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.comp e.symm.toMonoidHom, hf.comp e.symm.surjective⟩
  · rintro ⟨f, hf⟩
    exact ⟨f.comp e.toMonoidHom, hf.comp e.surjective⟩

/-- `thmA_of_inputs`, with the rank-`≤ 1` case, the `H²` vanishing for HNN extensions and the
finite detection step of §9 taken as hypotheses `hsmall`, `hH2`, `hdet` (instantiated by
`sec2_small_rank_proof`, `sec9_H2_zero_HNN_proof` and `sec9_finite_detection_proof`). -/
theorem thmA_of_inputs_wired {G : Type u} [Group G] [Group.FG G] [Group.ResiduallyFinite G]
    {α : Type v} (h : SameFiniteQuotients G (FreeGroup α))
    (hJZ : ∀ p : ℕ, p.Prime → ResiduallyP p G)
    (hPart1 : 2 ≤ Nat.card α →
      ∃ (W : Subgroup G) (n b : ℕ) (A B : Subgroup (FreeGroup (Fin n))) (φ : A ≃* B)
        (y : Fin b → A),
        W.FiniteIndex ∧ Nonempty (W ≃* HNNExtension (FreeGroup (Fin n)) A B φ) ∧
        IsFreeFactor A ∧ IsFreeFactor B ∧ Acylindrical φ ∧
        Subgroup.closure (Set.range y) = ⊤ ∧ (1 + W.index * (Nat.card α - 1)) + b = n + 1)
    (hP78 : ∀ (n : ℕ) (A B : Subgroup (FreeGroup (Fin n))) (φ : A ≃* B),
      IsFreeFactor A → IsFreeFactor B → Acylindrical φ →
      ¬ IsFreeGroup (HNNExtension (FreeGroup (Fin n)) A B φ) →
      ∀ (p : ℕ) [Fact p.Prime],
        ∃ (P : Rep.{w} (ZMod p) (HNNExtension (FreeGroup (Fin n)) A B φ)) (_ : Module.Finite (ZMod p) P)
          (z : groupCohomology (Rep.leftRegular (ZMod p) (HNNExtension (FreeGroup (Fin n)) A B φ)) 2)
          (f : groupCohomology (Rep.leftRegular (ZMod p) (HNNExtension (FreeGroup (Fin n)) A B φ)) 2
            →ₗ[ZMod p] P),
          f z ≠ 0 ∧ ∀ (w : HNNExtension (FreeGroup (Fin n)) A B φ)
            (d : groupCohomology (Rep.leftRegular (ZMod p) (HNNExtension (FreeGroup (Fin n)) A B φ)) 2),
            f (groupCohomology.map (MonoidHom.id _)
              (Rep.leftRegularHom (Rep.leftRegular (ZMod p) (HNNExtension (FreeGroup (Fin n)) A B φ))
                (MonoidAlgebra.single w⁻¹ 1)) 2 d) = P.ρ w (f d))
    (hS : ∀ W : Subgroup G, W.FiniteIndex → IsFreeGroup W → (∀ g : G, g ≠ 1 → orderOf g = 0) →
      IsFreeGroup G)
    (hsmall : Finite α → Nat.card α ≤ 1 → Nonempty (G ≃* FreeGroup α))
    (hH2 : ∀ {n a b : ℕ} {A B : Subgroup (FreeGroup (Fin n))} (φ : A ≃* B)
      [Group.FG (HNNExtension (FreeGroup (Fin n)) A B φ)],
      SameFiniteQuotients (HNNExtension (FreeGroup (Fin n)) A B φ) (FreeGroup (Fin a)) →
      ∀ (y : Fin b → A), Subgroup.closure (Set.range y) = ⊤ → a + b = n + 1 →
      ∀ (p : ℕ) [Fact p.Prime] (M : Rep (ZMod p) (HNNExtension (FreeGroup (Fin n)) A B φ)),
        Module.Finite (ZMod p) M → Subsingleton (groupCohomology M 2))
    (hdet : ∀ {n : ℕ} {A B : Subgroup (FreeGroup (Fin n))} (φ : A ≃* B), IsFreeFactor A →
      ∀ (p : ℕ) [Fact p.Prime],
      (∃ (P : Rep.{w} (ZMod p) (HNNExtension (FreeGroup (Fin n)) A B φ)) (_ : Module.Finite (ZMod p) P)
          (z : groupCohomology (Rep.leftRegular (ZMod p) (HNNExtension (FreeGroup (Fin n)) A B φ)) 2)
          (f : groupCohomology (Rep.leftRegular (ZMod p) (HNNExtension (FreeGroup (Fin n)) A B φ)) 2
            →ₗ[ZMod p] P),
          f z ≠ 0 ∧ ∀ (w : HNNExtension (FreeGroup (Fin n)) A B φ)
            (d : groupCohomology (Rep.leftRegular (ZMod p) (HNNExtension (FreeGroup (Fin n)) A B φ)) 2),
            f (groupCohomology.map (MonoidHom.id _)
              (Rep.leftRegularHom (Rep.leftRegular (ZMod p) (HNNExtension (FreeGroup (Fin n)) A B φ))
                (MonoidAlgebra.single w⁻¹ 1)) 2 d) = P.ρ w (f d)) →
      ∃ M : Rep (ZMod p) (HNNExtension (FreeGroup (Fin n)) A B φ),
        Module.Finite (ZMod p) M ∧ Nontrivial (groupCohomology M 2)) :
    Nonempty (G ≃* FreeGroup α) := by
  have hB : TheoremBStatement := fun n A B φ hA hB' hac hnf p _ =>
    hdet φ hA p (hP78 n A B φ hA hB' hac hnf p)
  have : Finite α := sec2_rank_finite_proof h
  by_cases h2 : 2 ≤ Nat.card α
  · obtain ⟨W, n, b, A, B, φ, y, hW, ⟨e⟩, hA, hB', hacyl, hy, hr⟩ := hPart1 h2
    have := hW
    refine thmA_of_inputs_core h hJZ ⟨W, n, A, B, φ, hW, ⟨e⟩, hA, hB', hacyl, ?_⟩ hB hS
    intro p _ M hM
    have hG : SameFiniteQuotients G (FreeGroup (Fin (Nat.card α))) :=
      sameFiniteQuotients_congr_right (FreeGroup.freeGroupCongr (Finite.equivFin α)) h
    have hWq := eq1_subgroup_quotients_proof h2 hG W
    have hHq := sameFiniteQuotients_congr_left e hWq
    have : Group.FG (HNNExtension (FreeGroup (Fin n)) A B φ) :=
      Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
    exact hH2 φ hHq y hy hr p M hM
  · exact hsmall inferInstance (by omega)

/-- Proof of `thmA_of_inputs`. -/
theorem thmA_of_inputs_proof {G : Type u} [Group G] [Group.FG G] [Group.ResiduallyFinite G]
    {α : Type v} (h : SameFiniteQuotients G (FreeGroup α))
    (hJZ : ∀ p : ℕ, p.Prime → ResiduallyP p G)
    (hPart1 : 2 ≤ Nat.card α →
      ∃ (W : Subgroup G) (n b : ℕ) (A B : Subgroup (FreeGroup (Fin n))) (φ : A ≃* B)
        (y : Fin b → A),
        W.FiniteIndex ∧ Nonempty (W ≃* HNNExtension (FreeGroup (Fin n)) A B φ) ∧
        IsFreeFactor A ∧ IsFreeFactor B ∧ Acylindrical φ ∧
        Subgroup.closure (Set.range y) = ⊤ ∧ (1 + W.index * (Nat.card α - 1)) + b = n + 1)
    (hP78 : ∀ (n : ℕ) (A B : Subgroup (FreeGroup (Fin n))) (φ : A ≃* B),
      IsFreeFactor A → IsFreeFactor B → Acylindrical φ →
      ¬ IsFreeGroup (HNNExtension (FreeGroup (Fin n)) A B φ) →
      ∀ (p : ℕ) [Fact p.Prime],
        ∃ (P : Rep (ZMod p) (HNNExtension (FreeGroup (Fin n)) A B φ)) (_ : Module.Finite (ZMod p) P)
          (z : groupCohomology (Rep.leftRegular (ZMod p) (HNNExtension (FreeGroup (Fin n)) A B φ)) 2)
          (f : groupCohomology (Rep.leftRegular (ZMod p) (HNNExtension (FreeGroup (Fin n)) A B φ)) 2
            →ₗ[ZMod p] P),
          f z ≠ 0 ∧ ∀ (w : HNNExtension (FreeGroup (Fin n)) A B φ)
            (d : groupCohomology (Rep.leftRegular (ZMod p) (HNNExtension (FreeGroup (Fin n)) A B φ)) 2),
            f (groupCohomology.map (MonoidHom.id _)
              (Rep.leftRegularHom (Rep.leftRegular (ZMod p) (HNNExtension (FreeGroup (Fin n)) A B φ))
                (MonoidAlgebra.single w⁻¹ 1)) 2 d) = P.ρ w (f d))
    (hS : ∀ W : Subgroup G, W.FiniteIndex → IsFreeGroup W → (∀ g : G, g ≠ 1 → orderOf g = 0) →
      IsFreeGroup G) :
    Nonempty (G ≃* FreeGroup α) :=
  thmA_of_inputs_wired h hJZ hPart1 hP78 hS
    (fun _ h1 => sec2_small_rank_proof h1 h)
    (fun φ _ hq y hy hr p _ M hM => sec9_H2_zero_HNN_proof φ hq y hy hr p M hM)
    (fun φ hA p _ hx => sec9_finite_detection_proof φ hA p hx)

end PRF
