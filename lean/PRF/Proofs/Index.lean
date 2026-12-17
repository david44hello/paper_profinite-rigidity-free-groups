-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PRF.Proofs.FiniteCoefficients
public import Mathlib.Data.Finite.Perm
public import Mathlib.Tactic.Group

/-!
# Finite quotients of subgroups of finite index

We count maps to each finite target via the action on cosets. A lift of
the permutation action to a wreath product is a nonabelian cocycle. After
choosing transporters, each such cocycle is specified by a homomorphism on
the stabilizer and arbitrary labels of the other cosets. Induction over the
subgroups of the target recovers the number of surjections.
-/

@[expose] public section
namespace PRF
universe u v

section Count
variable {Q : Type} [Group Q] [Finite Q]
variable (G : Type*) [Group G] [Group.FG G]

private noncomputable def rangeCount (K : Subgroup Q) := Nat.card {f : G →* Q // f.range = K}

private def restrictTarget (K : Subgroup Q) :
    (G →* K) ≃ {f : G →* Q // f.range ≤ K} where
  toFun f := ⟨K.subtype.comp f, by rintro _ ⟨x, rfl⟩; exact (f x).property⟩
  invFun f := f.val.codRestrict K (fun x => f.property ⟨x, rfl⟩)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem rangeCount_sum [Fintype (Subgroup Q)] [DecidableLE (Subgroup Q)]
    (K : Subgroup Q) :
    Nat.card (G →* K) = ∑ L : Subgroup Q with L ≤ K, rangeCount G L := by
  classical
  have := finite_homs (G := G) (B := Q)
  let := Fintype.ofFinite (G →* Q)
  let fs := Finset.univ.filter (fun f : G →* Q => f.range ≤ K)
  let ks := Finset.univ.filter (fun L : Subgroup Q => L ≤ K)
  have h : Set.MapsTo (fun f : G →* Q => f.range) (fs : Set (G →* Q)) (ks : Set (Subgroup Q)) :=
    fun _ hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  rw [Nat.card_congr (restrictTarget G K), Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_eq_sum_card_fiberwise h]
  refine Finset.sum_congr rfl fun L hL => ?_
  have hle := (Finset.mem_filter.mp hL).2
  unfold rangeCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply congrArg Finset.card
  ext f
  simp only [fs, Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_iff_right_of_imp (fun e => e.le.trans hle)

private theorem same_quotients_of_counts {G : Type*} [Group G] [Group.FG G]
    {F : Type*} [Group F] [Group.FG F]
    (counts : ∀ (P : Type) [Group P] [Finite P], Nat.card (G →* P) = Nat.card (F →* P)) :
    SameFiniteQuotients G F := by
  classical
  intro Q _ _
  let := Fintype.ofFinite (Subgroup Q)
  have he (K : Subgroup Q) : rangeCount G K = rangeCount F K := by
    induction K using WellFoundedLT.induction with
    | ind K ih =>
      let ks := Finset.univ.filter (fun L : Subgroup Q => L ≤ K)
      have hK : K ∈ ks := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      have ht := (rangeCount_sum G K).symm.trans ((counts K).trans (rangeCount_sum F K))
      rw [← Finset.sum_erase_add ks _ hK, ← Finset.sum_erase_add ks (rangeCount F) hK] at ht
      have hsub : ∑ L ∈ ks.erase K, rangeCount G L = ∑ L ∈ ks.erase K, rangeCount F L := by
        refine Finset.sum_congr rfl fun L hL => ih L ?_
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hL
        exact lt_of_le_of_ne (Finset.mem_filter.mp hm).2 hne
      rw [hsub] at ht
      exact Nat.add_left_cancel ht
  have := finite_homs (G := G) (B := Q)
  have := finite_homs (G := F) (B := Q)
  have htop := congrArg (fun n : ℕ => 0 < n) (he ⊤)
  simpa only [rangeCount, MonoidHom.range_eq_top, Nat.card_pos_iff, and_iff_left_of_imp,
    nonempty_subtype, eq_iff_iff] using htop

end Count

section Cocycle

variable (G : Type*) [Group G] (X : Type*) [MulAction G X] (Q : Type) [Group Q]

private def reindex : Equiv.Perm X →* MulAut (X → Q) where
  toFun σ := MulEquiv.arrowCongr σ (MulEquiv.refl Q)
  map_one' := rfl
  map_mul' _ _ := rfl

private abbrev Wreath := SemidirectProduct (X → Q) (Equiv.Perm X) (reindex X Q)
private abbrev Cocycle :=
  {c : G → X → Q // ∀ g h x, c (g * h) x = c g x * c h (g⁻¹ • x)}

private def wreathProj : Wreath X Q →* Equiv.Perm X := SemidirectProduct.rightHom

private def cocycleLifts :
    Cocycle G X Q ≃
    {f : G →* Wreath X Q // (wreathProj X Q).comp f = MulAction.toPermHom G X} where
  toFun c := ⟨MonoidHom.mk' (fun g => ⟨c.val g, MulAction.toPermHom G X g⟩)
    (fun g h => SemidirectProduct.ext (funext (c.property g h))
      (map_mul (MulAction.toPermHom G X) g h)), DFunLike.ext _ _ fun _ => rfl⟩
  invFun f := ⟨fun g => (f.val g).left, by
    intro g h x
    have hr : (f.val g).right = MulAction.toPermHom G X g := DFunLike.congr_fun f.property g
    dsimp only
    rw [map_mul f.val, SemidirectProduct.mul_left, hr]
    rfl⟩
  left_inv _ := rfl
  right_inv f := Subtype.ext (DFunLike.ext _ _ fun g =>
    SemidirectProduct.ext rfl (DFunLike.congr_fun f.property g).symm)

private def wreathFiber (σ : Equiv.Perm X) :
    {w : Wreath X Q // wreathProj X Q w = σ} ≃ (X → Q) where
  toFun w := w.val.left
  invFun b := ⟨⟨b, σ⟩, rfl⟩
  left_inv w := Subtype.ext (SemidirectProduct.ext rfl w.property.symm)
  right_inv _ := rfl

private theorem cocycle_card [Finite Q] [Finite X] [Group.FG G] {r : ℕ}
    (h : SameFiniteQuotients G (FreeGroup (Fin r))) :
    Nat.card (Cocycle G X Q) = (Nat.card Q ^ Nat.card X) ^ r := by
  have : Finite (Wreath X Q) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨t, ⟨e⟩⟩ := lift_fiber_equiv (G := G) (F := FreeGroup (Fin r)) h
    (wreathProj X Q) (MulAction.toPermHom G X)
  let e' : Cocycle G X Q ≃ (Fin r → X → Q) := (cocycleLifts G X Q).trans <| e.trans <|
    (free_lift_equiv (wreathProj X Q) t).trans <|
      Equiv.piCongrRight fun i => wreathFiber X Q (t (FreeGroup.of i))
  rw [Nat.card_congr e', Nat.card_fun, Nat.card_fin, Nat.card_fun]

end Cocycle

section Transport

variable {G : Type*} [Group G] (U : Subgroup G) (Q : Type) [Group Q]

/-- Labelling also the base coset avoids a subtraction in the exponent. -/
private theorem transport_card :
    Nat.card (Cocycle G (G ⧸ U) Q) * Nat.card Q =
      Nat.card (U →* Q) * Nat.card ((G ⧸ U) → Q) := by
  classical
  let x₀ : G ⧸ U := ↑(1 : G)
  let s : G ⧸ U → G := fun x => if x = x₀ then 1 else x.out
  have hs (x : G ⧸ U) : (↑(s x) : G ⧸ U) = x := by
    by_cases h : x = x₀
    · subst x; simp [s, x₀]
    · simp [s, h]
  have hs₀ : s x₀ = 1 := by simp [s]
  have fix (u : U) : u.val⁻¹ • x₀ = x₀ := by
    change (↑(u.val⁻¹ * 1) : G ⧸ U) = ↑(1 : G)
    rw [mul_one, QuotientGroup.eq, inv_inv, mul_one]
    exact u.property
  have move (x : G ⧸ U) : (s x)⁻¹ • x = x₀ := by
    have he : s x • x₀ = x := by
      change (↑(s x * 1) : G ⧸ U) = x
      rw [mul_one, hs]
    exact inv_smul_eq_iff.mpr he.symm
  let b (g : G) (x : G ⧸ U) : U :=
    ⟨(s x)⁻¹ * (g * s (g⁻¹ • x)), by
      rw [← QuotientGroup.eq]
      change _ = g • (↑(s (g⁻¹ • x)) : G ⧸ U)
      rw [hs, hs, smul_inv_smul]⟩
  have hb (g h : G) (x : G ⧸ U) : b (g * h) x = b g x * b h (g⁻¹ • x) := by
    apply Subtype.ext
    simp [b, mul_smul, mul_assoc]
  have hb₀ (u : U) : b u x₀ = u := by
    apply Subtype.ext
    simp only [b, fix, hs₀, inv_one, mul_one, one_mul]
  have hbs (x : G ⧸ U) : b (s x) x = 1 := by
    apply Subtype.ext
    simp [b, move, hs₀]
  let F (c : Cocycle G (G ⧸ U) Q) (z : Q) : U →* Q :=
    MonoidHom.mk' (fun u => z⁻¹ * c.val u x₀ * z) (by
      intro u v
      rw [Subgroup.coe_mul, c.property, fix]
      group)
  let labels (c : Cocycle G (G ⧸ U) Q) (z : Q) : G ⧸ U → Q :=
    fun x => c.val (s x) x * z
  let D (f : U →* Q) (l : G ⧸ U → Q) : Cocycle G (G ⧸ U) Q :=
    ⟨fun g x => l x * f (b g x) * (l (g⁻¹ • x))⁻¹, by
      intro g h x
      dsimp only
      rw [hb, map_mul f, mul_inv_rev, mul_smul]
      group⟩
  have hbase (c : Cocycle G (G ⧸ U) Q) (z : Q) : labels c z x₀ = z := by
    have he := c.property 1 1 x₀
    simp only [one_mul, inv_one, one_smul] at he
    have h1 : c.val 1 x₀ = 1 := by
      exact mul_left_cancel (show c.val 1 x₀ * c.val 1 x₀ = c.val 1 x₀ * 1 by
        rw [mul_one, ← he])
    dsimp only [labels]
    rw [hs₀, h1, one_mul]
  rw [← Nat.card_prod, ← Nat.card_prod]
  apply Nat.card_congr
  refine ⟨fun p => (F p.1 p.2, labels p.1 p.2), fun p => (D p.1 p.2, p.2 x₀), ?_, ?_⟩
  · rintro ⟨c,z⟩
    refine Prod.ext (Subtype.ext ?_) (hbase c z)
    funext g x
    have eq : s x * (b g x).val = g * s (g⁻¹ • x) := mul_inv_cancel_left _ _
    have he := congrArg (fun t => c.val t x) eq
    change c.val (s x * (b g x).val) x = c.val (g * s (g⁻¹ • x)) x at he
    rw [c.property (s x) (b g x).val, c.property g (s (g⁻¹ • x)), move] at he
    change c.val (s x) x * z * (z⁻¹ * c.val (b g x) x₀ * z) *
      (c.val (s (g⁻¹ • x)) (g⁻¹ • x) * z)⁻¹ = c.val g x
    rw [← mul_assoc _ _ z, ← mul_assoc, mul_inv_cancel_right, he]
    group
  · rintro ⟨f,l⟩
    refine Prod.ext (DFunLike.ext _ _ fun u => ?_) (funext fun x => ?_)
    · change (l x₀)⁻¹ * (l x₀ * f (b u x₀) * (l (u.val⁻¹ • x₀))⁻¹) * l x₀ = f u
      rw [hb₀, fix]
      group
    · change l x * f (b (s x) x) * (l ((s x)⁻¹ • x))⁻¹ * l x₀ = l x
      rw [move, hbs, map_one]
      group

end Transport

/-- Formula (1) in terms of finite quotients. -/
theorem eq1_subgroup_quotients_proof {G : Type u} [Group G] [Group.FG G] {r : ℕ} (hr : 2 ≤ r)
    (h : SameFiniteQuotients G (FreeGroup (Fin r))) (U : Subgroup G) [U.FiniteIndex] :
    SameFiniteQuotients U (FreeGroup (Fin (1 + U.index * (r - 1)))) := by
  apply same_quotients_of_counts
  intro Q _ _
  have hcount := transport_card U Q
  rw [cocycle_card G (G ⧸ U) Q h, Nat.card_fun, ← U.index_eq_card, ← pow_mul] at hcount
  rw [← Nat.card_congr (FreeGroup.lift (α := Fin (1 + U.index * (r - 1))) (β := Q)),
    Nat.card_fun, Nat.card_fin]
  apply Nat.mul_right_cancel (m := Nat.card Q ^ U.index) (pow_pos Nat.card_pos _)
  rw [← hcount, ← pow_add, ← pow_succ]
  have he : U.index * r + 1 = 1 + U.index * (r - 1) + U.index := by
    have hh := congrArg (fun n => U.index * n) (show r - 1 + 1 = r by omega)
    rw [Nat.mul_add, Nat.mul_one] at hh
    omega
  rw [he]

end PRF
