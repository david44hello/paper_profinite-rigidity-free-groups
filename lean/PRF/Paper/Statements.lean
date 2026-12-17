-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PRF.Defs
public import PRF.Proofs.Detection
public import PRF.Proofs.Assembly
public import PRF.Proofs.SmallRank
public import PRF.Proofs.Completion
public import PRF.Proofs.Middle
public import PRF.Proofs.Vanishing
public import PRF.Proofs.NormalizerInG
public import PRF.Proofs.Indicable
public import PRF.Proofs.Separation
public import PRF.Proofs.Rank
public import PRF.Proofs.Swindle
public import PRF.Proofs.Index
public import PRF.Proofs.Frobenius
public import PRF.Proofs.FiniteCoefficients
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Statements

One theorem per formalized claim of the paper *Absolute profinite rigidity of free groups*.
Each docstring names the claim of the paper.

Scope. Part 1 of the paper (§§3–6: Lemmas 3.1, 4.1, 5.2, 6.1, the HNN splitting of §5 and its
classifying complex) and the proof of Theorem B (§§7–8: Lemma 7.2, Propositions 7.1 and 8.1)
rest on Novikov rings and division rings of fractions [F], [J21], [JZ], Bass–Serre trees,
hyperbolic groups [M], [M14], [M15], [MM], [MS], Stallings' theorem [S] and the Lang–Weil
estimates [SV]; they are not formalized here. The assembled proof of Theorem A
(`thmA_of_inputs`) takes their outputs as explicit hypotheses, each named in its docstring. Theorem B
is not stated as a theorem here: its statement is `PRF.TheoremBStatement`, and its final step from
Propositions 7.1 and 8.1 is `sec9_finite_detection`.
-/

@[expose] public section

namespace PRF

universe u v w

/-! ## §2: finite quotients and cocycles -/

/-- §2: "Write `r` for the rank of `F`, which is finite since the ranks of elementary abelian
quotients are bounded." -/
theorem sec2_rank_finite {G : Type u} [Group G] [Group.FG G] {α : Type v}
    (h : SameFiniteQuotients G (FreeGroup α)) : Finite α :=
  sec2_rank_finite_proof h

/-- §2: "We can use the equivalent assumption `Ĝ ≃ F̂_r`": finitely generated groups with the
same finite quotients have isomorphic profinite completions. -/
theorem sec2_completion_iso {G H : Type u} [Group G] [Group H] [Group.FG G] [Group.FG H]
    (h : SameFiniteQuotients G H) :
    Nonempty (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≅
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H)) :=
  sec2_completion_iso_proof h

/-- §2: "The cases `r = 0, 1` follow by residual finiteness and abelianization." -/
theorem sec2_small_rank {G : Type u} [Group G] [Group.FG G] [Group.ResiduallyFinite G]
    {α : Type v} [Finite α] (hα : Nat.card α ≤ 1) (h : SameFiniteQuotients G (FreeGroup α)) :
    Nonempty (G ≃* FreeGroup α) :=
  sec2_small_rank_proof hα h

/-- §3: "If `s = 0` the map `F_r → G` is an isomorphism": if `r` elements generate `G` and `G` has
the same finite quotients as `F_r`, the induced map `F_r → G` is bijective. -/
theorem sec2_s_zero {G : Type u} [Group G] {r : ℕ} (x : Fin r → G)
    (hx : Subgroup.closure (Set.range x) = ⊤) (h : SameFiniteQuotients G (FreeGroup (Fin r))) :
    Function.Bijective (FreeGroup.lift x) :=
  sec2_s_zero_proof x hx h

/-- §2: a group that is residually `p` for every prime `p` "is torsion-free, and every nontrivial
finitely generated subgroup maps onto `ℤ`". -/
theorem sec2_torsionFree_indicable {G : Type u} [Group G]
    (h : ∀ p : ℕ, p.Prime → ResiduallyP p G) :
    (∀ g : G, g ≠ 1 → orderOf g = 0) ∧
      ∀ C : Subgroup G, C.FG → C ≠ ⊥ → ∃ f : C →* Multiplicative ℤ, Function.Surjective f :=
  sec2_torsionFree_indicable_proof h

/-- §2, (1): for a subgroup `U` of finite index, the profinite completion of `U` is free
profinite of rank `a(U) = 1 + [G : U](r - 1)`; equivalently `U` has the same finite quotients as
the free group of that rank (here `r ≥ 2`, as in the paper). -/
theorem eq1_subgroup_quotients {G : Type u} [Group G] [Group.FG G] {r : ℕ} (hr : 2 ≤ r)
    (h : SameFiniteQuotients G (FreeGroup (Fin r))) (U : Subgroup G) [U.FiniteIndex] :
    SameFiniteQuotients U (FreeGroup (Fin (1 + U.index * (r - 1)))) :=
  eq1_subgroup_quotients_proof hr h U

/-- §2, (2): for a finite-dimensional representation `M` of `U` over a finite field,
`dim Z¹(U, M) = a(U) dim M`, where `U` has the same finite quotients as the free group of rank
`a = a(U)`. -/
theorem eq2_dim {U : Type u} [Group U] [Group.FG U] {a : ℕ}
    (h : SameFiniteQuotients U (FreeGroup (Fin a))) {k : Type v} [Field k] [Finite k]
    {M : Type w} [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    (ρ : Representation k U M) :
    Module.finrank k (crossedHoms ρ) = a * Module.finrank k M :=
  eq2_dim_proof h ρ

/-- §2, after (2): "a surjection of finite modules induces a surjection on crossed
homomorphisms". -/
theorem eq2_surj {U : Type u} [Group U] [Group.FG U] {a : ℕ}
    (h : SameFiniteQuotients U (FreeGroup (Fin a))) {k : Type v} [Field k] [Finite k]
    {M N : Type w} [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    [AddCommGroup N] [Module k N] [FiniteDimensional k N]
    (ρ : Representation k U M) (σ : Representation k U N) (f : M →ₗ[k] N)
    (hf : Function.Surjective f) (hfeq : ∀ (g : U) (m : M), f (ρ g m) = σ g (f m))
    (c : U → N) (hc : c ∈ crossedHoms σ) :
    ∃ c' ∈ crossedHoms ρ, (fun g => f (c' g)) = c :=
  eq2_surj_proof h ρ σ f hf hfeq c hc

/-! ## §5: the normalizer lemma -/

/-- Lemma 5.1. No nontrivial finitely generated subgroup of `N = ker χ` is normalized by an
element of `H` on which `χ` is nonzero. Hypotheses from the paper's setting: every finite-index
subgroup of `H` has the same finite quotients as a free group of finite rank (§2, (1)), and `H`
is residually `2` ([JZ, Theorem 1.1], as recalled in §2). -/
theorem lemma_5_1 {H : Type u} [Group H] [Group.FG H]
    (hfq : ∀ U : Subgroup H, U.FiniteIndex → ∃ a : ℕ, SameFiniteQuotients U (FreeGroup (Fin a)))
    (hres : ResiduallyP 2 H) (χ : H →* Multiplicative ℤ)
    (C : Subgroup H) (hC : C.FG) (hne : C ≠ ⊥) (hCN : C ≤ χ.ker)
    (v : H) (hv : v ∈ Subgroup.normalizer (C : Set H)) : χ v = 1 :=
  lemma_5_1_proof hfq hres χ C hC hne hCN v hv

/-- Lemma 5.1 in the setting of the paper: `G` finitely generated with the same finite quotients
as the free group `F_r` (`r ≥ 2`), `H` of finite index in `G`, and `G` residually `2`
([JZ, Theorem 1.1], as recalled in §2). No nontrivial finitely generated subgroup of `ker χ`
is normalized by an element of `H` on which `χ` is nonzero. -/
theorem lemma_5_1_in_G {G : Type u} [Group G] [Group.FG G] {r : ℕ} (hr : 2 ≤ r)
    (h : SameFiniteQuotients G (FreeGroup (Fin r))) (hres : ResiduallyP 2 G)
    (H : Subgroup G) [H.FiniteIndex] (χ : H →* Multiplicative ℤ)
    (C : Subgroup H) (hC : C.FG) (hne : C ≠ ⊥) (hCN : C ≤ χ.ker)
    (v : H) (hv : v ∈ Subgroup.normalizer (C : Set H)) : χ v = 1 :=
  lemma_5_1_in_G_proof hr h hres H χ C hC hne hCN v hv

/-- Lemma 5.2, last step: "If any noncyclic factors occur, their conjugacy classes in `N` are
permuted by every automorphism of `N` … The permutation acts on a finite nonempty set. A power of
the deck lift followed by an inner automorphism of `N` would then normalize one of these
factors, contrary to Lemma 5.1." Here: a finite nonempty family of nontrivial finitely
generated subgroups of `N = ker χ` cannot be mapped into itself, up to conjugacy in `N`, by
conjugation with an element `t` of nonzero height (same setting as `lemma_5_1_in_G`). -/
theorem lemma_5_2_step {G : Type u} [Group G] [Group.FG G] {r : ℕ} (hr : 2 ≤ r)
    (h : SameFiniteQuotients G (FreeGroup (Fin r))) (hres : ResiduallyP 2 G)
    (H : Subgroup G) [H.FiniteIndex] (χ : H →* Multiplicative ℤ) (t : H) (ht : χ t ≠ 1)
    (S : Finset (Subgroup H)) (hS : S.Nonempty)
    (hK : ∀ K ∈ S, K.FG ∧ K ≠ ⊥ ∧ K ≤ χ.ker)
    (hperm : ∀ K ∈ S, ∃ K' ∈ S, ∃ n ∈ χ.ker,
      K.map (MulAut.conj t).toMonoidHom = K'.map (MulAut.conj n).toMonoidHom) : False :=
  lemma_5_2_step_proof hr h hres H χ t ht S hS hK hperm

/-! ## §7: the stabilization in Proposition 7.1 -/

/-- Proof of Proposition 7.1, last paragraph: if `P` is countably generated projective, then
`P ⊕ R^(ℕ)` is free of countably infinite rank. -/
theorem prop71_swindle {R : Type u} [Ring R] {P : Type v} [AddCommGroup P] [Module R P]
    [Module.Projective R P] (hP : ∃ s : Set P, s.Countable ∧ Submodule.span R s = ⊤) :
    Nonempty (Module.Basis ℕ R (P × (ℕ →₀ R))) :=
  prop71_swindle_proof hP

/-! ## §8: the Frobenius point -/

/-- §8, the Frobenius point: coordinatewise `Fr^e` is an invertible `k`-linear operator `T` on
`(k')ⁿ`, and if `ρ(θ a) = Fr^e(ρ(a))` entrywise for `a ∈ A`, then sending `t` to `T` gives an
action of the HNN extension `W` (here `k = 𝔽_p` and `Fr` raises coordinates to the power `p`). -/
theorem sec8_frobenius_action {V : Type u} [Group V] {A B : Subgroup V} (φ : A ≃* B)
    {p : ℕ} [Fact p.Prime] {K : Type v} [Field K] [Fintype K] [CharP K p] [Algebra (ZMod p) K]
    {n : ℕ} (ρ : V →* Matrix.GeneralLinearGroup (Fin n) K) (e : ℕ)
    (hρ : ∀ a : A, ((ρ (φ a : V) : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      ((ρ (a : V) : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K).map
        (fun x => x ^ p ^ e)) :
    ∃ σ : HNNExtension V A B φ →* ((Fin n → K) ≃ₗ[ZMod p] (Fin n → K)),
      (∀ (g : V) (x : Fin n → K), σ (HNNExtension.of g) x =
        ((ρ g : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K).mulVec x) ∧
      ∀ (x : Fin n → K) (i : Fin n), σ HNNExtension.t x i = x i ^ p ^ e :=
  sec8_frobenius_action_proof φ ρ e hρ

/-! ## §9: proofs of the theorems -/

/-- Proof of Theorem A, from (2): `dim H¹(W, M) = (a(W) - 1) dim M + dim H⁰(W, M)`, with
`H¹ = Z¹/B¹` (crossed modulo principal crossed homomorphisms) and `H⁰ = M^W`. -/
theorem sec9_dim_H1 {U : Type u} [Group U] [Group.FG U] {a : ℕ}
    (h : SameFiniteQuotients U (FreeGroup (Fin a))) {k : Type v} [Field k] [Finite k]
    {M : Type w} [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    (ρ : Representation k U M) :
    (Module.finrank k (crossedHoms ρ) : ℤ) - Module.finrank k (principalCrossedHoms ρ) =
      ((a : ℤ) - 1) * Module.finrank k M + Module.finrank k ρ.invariants :=
  sec9_dim_H1_proof h ρ

/-- Proof of Theorem A: "The Euler characteristic of the cochain complex is `(1 - a(W)) dim M`
by (7). Hence `H²(W, M) = 0`." For a cochain complex `C⁰ → C¹ → C² → 0` of finite-dimensional
spaces with Euler characteristic `(1 - a) m` and `dim H¹ = (a - 1) m + dim H⁰`, the top cohomology
vanishes. -/
theorem sec9_H2_vanishing {k : Type u} [Field k] {C₀ C₁ C₂ : Type v}
    [AddCommGroup C₀] [Module k C₀] [AddCommGroup C₁] [Module k C₁]
    [AddCommGroup C₂] [Module k C₂]
    [FiniteDimensional k C₀] [FiniteDimensional k C₁] [FiniteDimensional k C₂]
    (d₀ : C₀ →ₗ[k] C₁) (d₁ : C₁ →ₗ[k] C₂) (hd : d₁ ∘ₗ d₀ = 0) (a m : ℕ)
    (hχ : (Module.finrank k C₀ : ℤ) - Module.finrank k C₁ + Module.finrank k C₂ =
      (1 - (a : ℤ)) * m)
    (hH1 : (Module.finrank k (LinearMap.ker d₁) : ℤ) - Module.finrank k (LinearMap.range d₀) =
      ((a : ℤ) - 1) * m + Module.finrank k (LinearMap.ker d₀)) :
    LinearMap.range d₁ = ⊤ :=
  sec9_H2_vanishing_proof d₀ d₁ hd a m hχ hH1

/-- Proof of Theorem A, last sentence: "Thus `G` is free, and the rank is `r` by
abelianization." -/
theorem sec9_rank {G : Type u} [Group G] {α : Type v} {β : Type w} [Finite α]
    (e : G ≃* FreeGroup β) (h : SameFiniteQuotients G (FreeGroup α)) :
    Nonempty (G ≃* FreeGroup α) :=
  sec9_rank_proof e h

/-- Proof of Theorem A, first paragraph, for the HNN extension itself: if `W` has the same finite
quotients as `F_a`, its edge group is generated by `b` elements and `a + b = n + 1` (the Euler
characteristic (7)), then `H²(W, M) = 0` for every finite-dimensional module `M` over a finite prime
field. (In the paper this follows from (2) and (7); here it is proved for the group cohomology
of `W` itself, from the HNN presentation.) -/
theorem sec9_H2_zero_HNN {n a b : ℕ} {A B : Subgroup (FreeGroup (Fin n))} (φ : A ≃* B)
    [Group.FG (HNNExtension (FreeGroup (Fin n)) A B φ)]
    (h : SameFiniteQuotients (HNNExtension (FreeGroup (Fin n)) A B φ) (FreeGroup (Fin a)))
    (y : Fin b → A) (hy : Subgroup.closure (Set.range y) = ⊤) (hr : a + b = n + 1)
    (p : ℕ) [Fact p.Prime] (M : Rep (ZMod p) (HNNExtension (FreeGroup (Fin n)) A B φ))
    (hM : Module.Finite (ZMod p) M) : Subsingleton (groupCohomology M 2) :=
  sec9_H2_zero_HNN_proof φ h y hy hr p M hM

/-- Proof of Theorem B (§9), from the joint conclusion of Propositions 7.1 and 8.1: if the top
cohomology `D = H²(W, kW)` (a left `kW`-module through right multiplication by `w⁻¹` on `kW`, as
in §7) admits a `kW`-module map `f` to a finite-dimensional module with `f z ≠ 0` for some `z`,
then `H²(W, M) ≠ 0` for some finite-dimensional module `M` over the finite prime field `k`. -/
theorem sec9_finite_detection {n : ℕ} {A B : Subgroup (FreeGroup (Fin n))} (φ : A ≃* B)
    (hA : IsFreeFactor A) (p : ℕ) [Fact p.Prime] :
    let W := HNNExtension (FreeGroup (Fin n)) A B φ
    let R := Rep.leftRegular (ZMod p) W
    (∃ (P : Rep (ZMod p) W) (_ : Module.Finite (ZMod p) P)
        (z : groupCohomology R 2) (f : groupCohomology R 2 →ₗ[ZMod p] P),
      f z ≠ 0 ∧ ∀ (w : W) (d : groupCohomology R 2),
        f (groupCohomology.map (MonoidHom.id W)
          (Rep.leftRegularHom R (MonoidAlgebra.single w⁻¹ 1)) 2 d) = P.ρ w (f d)) →
    ∃ M : Rep (ZMod p) W, Module.Finite (ZMod p) M ∧ Nontrivial (groupCohomology M 2) :=
  sec9_finite_detection_proof φ hA p

/-- Proof of Theorem A, assembled from explicit inputs:
* `hJZ`: `G` is residually `p` for every prime `p` ([JZ, Theorem 1.1], as recalled in §2);
* `hPart1`: for rank `r ≥ 2` (the case treated in §§3–6; ranks `0, 1` are `sec2_small_rank`),
  the geometric output of §§3–6: a subgroup `W` of finite index which is an HNN extension of
  the free group of rank `n` over free factors, acylindrical (Lemma 6.1), whose edge group is
  generated by `b` elements, with the Euler characteristic (7): `a(W) + b = n + 1`, where
  `a(W) = 1 + [G : W](r - 1)` as in (1). The vanishing `H²(W, M) = 0` is then proved
  (`sec9_H2_zero_HNN`, with (1) from `eq1_subgroup_quotients`);
* `hP78`: the joint conclusion of Propositions 7.1 and 8.1 for every nonfree HNN extension as in
  Theorem B (a nonzero detection of `H²(W, kW)` in a finite-dimensional module); Theorem B then
  follows by `sec9_finite_detection`;
* `hS`: Stallings' theorem [S], at the instance used in §9: a finitely generated torsion-free
  group with a free subgroup of finite index is free (also stated as 5.B.3 in J. R. Stallings,
  *Group Theory and Three-Dimensional Manifolds*, Yale University Press, 1971, p. 58). -/
theorem thmA_of_inputs {G : Type u} [Group G] [Group.FG G] [Group.ResiduallyFinite G]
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
  thmA_of_inputs_proof h hJZ hPart1 hP78 hS

end PRF
