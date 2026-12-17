-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PRF.Defs
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Small rank (§2 of *Absolute profinite rigidity of free groups*)

`sec2_small_rank_proof`: the cases `r = 0, 1` of Theorem A, by residual finiteness and the
structure of finitely generated abelian groups.
-/

@[expose] public section

namespace PRF

open DirectSum

universe u v w

section Transport

/-- Composing with an isomorphism of targets preserves the existence of a surjection. -/
private lemma exists_surj_of_mulEquiv {G : Type u} [Group G] {Q₁ : Type v} {Q₂ : Type w}
    [Group Q₁] [Group Q₂] (e : Q₁ ≃* Q₂) :
    (∃ f : G →* Q₁, Function.Surjective f) → ∃ f : G →* Q₂, Function.Surjective f := by
  rintro ⟨f, hf⟩
  exact ⟨e.toMonoidHom.comp f, e.surjective.comp hf⟩

/-- A copy of `Fin n` carrying no algebraic instances. -/
private def FinCarrier (n : ℕ) : Type := Fin n

/-- `SameFiniteQuotients` tests quotients in `Type`; it transfers to finite groups in any
universe. -/
private lemma sfq_iff {G : Type u} {H : Type v} [Group G] [Group H]
    (h : SameFiniteQuotients G H) (Q : Type w) [Group Q] [Finite Q] :
    (∃ f : G →* Q, Function.Surjective f) ↔ (∃ f : H →* Q, Function.Surjective f) := by
  let e : FinCarrier (Nat.card Q) ≃ Q := (Finite.equivFin Q).symm
  let : Group (FinCarrier (Nat.card Q)) := e.group
  have : Finite (FinCarrier (Nat.card Q)) := Finite.of_equiv Q e.symm
  let φ : FinCarrier (Nat.card Q) ≃* Q := e.mulEquiv
  have key := h (FinCarrier (Nat.card Q))
  exact ⟨fun hG => exists_surj_of_mulEquiv φ (key.mp (exists_surj_of_mulEquiv φ.symm hG)),
    fun hH => exists_surj_of_mulEquiv φ (key.mpr (exists_surj_of_mulEquiv φ.symm hH))⟩

/-- `SameFiniteQuotients` is invariant under isomorphism of the second group. -/
private lemma sfq_congr {G : Type u} {H : Type v} {H' : Type w} [Group G] [Group H] [Group H']
    (h : SameFiniteQuotients G H) (e : H ≃* H') : SameFiniteQuotients G H' := by
  intro Q _ _
  rw [h Q]
  exact ⟨fun ⟨f, hf⟩ => ⟨f.comp e.symm.toMonoidHom, hf.comp e.symm.surjective⟩,
    fun ⟨f, hf⟩ => ⟨f.comp e.toMonoidHom, hf.comp e.surjective⟩⟩

end Transport

section Trivial

/-- A residually finite group with the finite quotients of a trivial group is trivial. -/
private lemma subsingleton_of_sfq {G : Type u} [Group G] [Group.ResiduallyFinite G]
    {F : Type v} [Group F] [Subsingleton F] (h : SameFiniteQuotients G F) : Subsingleton G := by
  refine ⟨fun x y => ?_⟩
  by_contra hne
  obtain ⟨N, hN⟩ := Group.exists_finiteIndexNormalSubgroup_of_residuallyFinite x y hne
  obtain ⟨f, hf⟩ := (sfq_iff h (G ⧸ N.toSubgroup)).mp
    ⟨QuotientGroup.mk' N.toSubgroup, QuotientGroup.mk'_surjective _⟩
  have : Subsingleton (G ⧸ N.toSubgroup) := hf.subsingleton
  exact hN (Subsingleton.elim _ _)

end Trivial

section Cyclic

/-- A surjective image of a commutative group is commutative. -/
private lemma comm_of_surj {A : Type u} {B : Type v} [CommGroup A] [Group B] (f : A →* B)
    (hf : Function.Surjective f) (a b : B) : a * b = b * a := by
  obtain ⟨a', rfl⟩ := hf a
  obtain ⟨b', rfl⟩ := hf b
  rw [← map_mul, mul_comm, map_mul]

/-- A residually finite group with the finite quotients of `ℤ` is commutative. -/
private lemma comm_of_sfq_int {G : Type u} [Group G] [Group.ResiduallyFinite G]
    (h : SameFiniteQuotients G (Multiplicative ℤ)) (x y : G) : x * y = y * x := by
  by_contra hne
  obtain ⟨N, hN⟩ := Group.exists_finiteIndexNormalSubgroup_of_residuallyFinite _ _ hne
  obtain ⟨f, hf⟩ := (sfq_iff h (G ⧸ N.toSubgroup)).mp
    ⟨QuotientGroup.mk' N.toSubgroup, QuotientGroup.mk'_surjective _⟩
  apply hN
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul]
  exact comm_of_surj f hf _ _

/-- `ℤ` does not map onto `R × R` for a nontrivial commutative ring `R`. -/
private lemma int_not_surj_prod {R : Type v} [CommRing R] [Nontrivial R]
    (f : Multiplicative ℤ →* Multiplicative (R × R)) : ¬ Function.Surjective f := by
  intro hf
  set a : R × R := Multiplicative.toAdd (f (Multiplicative.ofAdd (1 : ℤ))) with ha
  have hk : ∀ x : Multiplicative ℤ,
      Multiplicative.toAdd (f x) = (Multiplicative.toAdd x) • a := by
    intro x
    have hx : x = (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd x) := by
      rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
      rfl
    conv_lhs => rw [hx]
    rw [map_zpow, toAdd_zpow]
  obtain ⟨k₁, hk₁⟩ := hf (Multiplicative.ofAdd ((1, 0) : R × R))
  obtain ⟨k₂, hk₂⟩ := hf (Multiplicative.ofAdd ((0, 1) : R × R))
  have e₁ := congrArg Multiplicative.toAdd hk₁
  have e₂ := congrArg Multiplicative.toAdd hk₂
  rw [hk] at e₁ e₂
  simp only [toAdd_ofAdd] at e₁ e₂
  have h11 := congrArg Prod.fst e₁
  have h12 := congrArg Prod.snd e₁
  have h21 := congrArg Prod.fst e₂
  have h22 := congrArg Prod.snd e₂
  simp only [Prod.smul_fst, Prod.smul_snd] at h11 h12 h21 h22
  simp only [zsmul_eq_mul] at h11 h12 h21 h22
  have : (1 : R) = 0 := by
    calc (1 : R) = (((Multiplicative.toAdd k₂ : ℤ) : R) * a.2) *
          (((Multiplicative.toAdd k₁ : ℤ) : R) * a.1) := by rw [h22, h11, one_mul]
      _ = (((Multiplicative.toAdd k₁ : ℤ) : R) * a.2) *
          (((Multiplicative.toAdd k₂ : ℤ) : R) * a.1) := by ring
      _ = 0 := by rw [h12, zero_mul]
  exact one_ne_zero this

/-- The reduction `ℤ → ℤ/q`, multiplicatively. -/
private noncomputable def intToZMod (q : ℕ) : Multiplicative ℤ →* Multiplicative (ZMod q) :=
  AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod q))

private lemma intToZMod_surjective (q : ℕ) : Function.Surjective (intToZMod q) := by
  intro z
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd z)
  exact ⟨Multiplicative.ofAdd k, by simp [intToZMod, hk]⟩

/-- A group with the finite quotients of `ℤ` is infinite. -/
private lemma not_finite_of_sfq_int {G : Type u} [Group G]
    (h : SameFiniteQuotients G (Multiplicative ℤ)) : ¬ Finite G := by
  intro hfin
  obtain ⟨f, hf⟩ := (sfq_iff h (Multiplicative (ZMod (Nat.card G + 1)))).mpr
    ⟨intToZMod _, intToZMod_surjective _⟩
  have hle := Nat.card_le_card_of_surjective f hf
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hle
  omega

/-- A group with the finite quotients of `ℤ` does not map onto `ℤ/q × ℤ/q` for `q > 1`. -/
private lemma not_surj_prod_of_sfq_int {G : Type u} [Group G]
    (h : SameFiniteQuotients G (Multiplicative ℤ)) (q : ℕ) [Fact (1 < q)]
    (f : G →* Multiplicative (ZMod q × ZMod q)) : ¬ Function.Surjective f := by
  intro hf
  obtain ⟨g, hg⟩ := (sfq_iff h (Multiplicative (ZMod q × ZMod q))).mp ⟨f, hf⟩
  exact int_not_surj_prod g hg

end Cyclic

section Structure

variable {n : ℕ} {ι : Type} {p : ι → ℕ} {e : ι → ℕ}

/-- `(x, t) ↦ (x 0, x 1) mod 2` from `ℤ^(n+2) × T`. -/
private lemma exists_surj_two (T : Type) [AddCommGroup T] :
    ∃ φ : (Fin (n + 2) →₀ ℤ) × T →+ ZMod 2 × ZMod 2, Function.Surjective φ := by
  let π : Fin (n + 2) → ((Fin (n + 2) →₀ ℤ) × T →+ ZMod 2) := fun i =>
    (Int.castAddHom (ZMod 2)).comp ((Finsupp.applyAddHom i).comp (AddMonoidHom.fst _ _))
  refine ⟨(π 0).prod (π 1), ?_⟩
  rintro ⟨a, b⟩
  obtain ⟨u, rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨w, rfl⟩ := ZMod.intCast_surjective b
  refine ⟨(Finsupp.single 0 u + Finsupp.single 1 w, 0), ?_⟩
  have h01 : (0 : Fin (n + 2)) ≠ 1 := by simp
  simp [π, h01, h01.symm]

/-- `(x, t) ↦ (x 0, t_i) mod p_i` from `ℤ × ⨁ ℤ/p^e` when `e i ≠ 0`. -/
private lemma exists_surj_prime (hp : ∀ i, (p i).Prime) (i : ι) (hi : e i ≠ 0) :
    ∃ φ : (Fin 1 →₀ ℤ) × (⨁ j : ι, ZMod (p j ^ e j)) →+ ZMod (p i) × ZMod (p i),
      Function.Surjective φ := by
  classical
  have : Fact (p i).Prime := ⟨hp i⟩
  let c : ZMod (p i ^ e i) →+* ZMod (p i) := ZMod.castHom (dvd_pow_self (p i) hi) (ZMod (p i))
  let π₁ : (Fin 1 →₀ ℤ) × (⨁ j : ι, ZMod (p j ^ e j)) →+ ZMod (p i) :=
    (Int.castAddHom (ZMod (p i))).comp ((Finsupp.applyAddHom 0).comp (AddMonoidHom.fst _ _))
  let π₂ : (Fin 1 →₀ ℤ) × (⨁ j : ι, ZMod (p j ^ e j)) →+ ZMod (p i) :=
    c.toAddMonoidHom.comp
      ((DirectSum.component ℤ ι (fun j => ZMod (p j ^ e j)) i).toAddMonoidHom.comp
        (AddMonoidHom.snd _ _))
  refine ⟨π₁.prod π₂, ?_⟩
  rintro ⟨a, b⟩
  obtain ⟨u, rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨w, rfl⟩ := ZMod.intCast_surjective b
  refine ⟨(Finsupp.single 0 u,
    DirectSum.lof ℤ ι (fun j => ZMod (p j ^ e j)) i (w : ZMod (p i ^ e i))), ?_⟩
  simp [π₁, π₂, c, DirectSum.component.lof_self]

/-- If all exponents vanish, the torsion part is trivial and `ℤ × T ≃ ℤ`. -/
private lemma addEquiv_int (he : ∀ i, e i = 0) :
    Nonempty ((Fin 1 →₀ ℤ) × (⨁ j : ι, ZMod (p j ^ e j)) ≃+ ℤ) := by
  have hsub : ∀ i, Subsingleton (ZMod (p i ^ e i)) := fun i =>
    ZMod.subsingleton_iff.mpr (by rw [he i, pow_zero])
  have : Subsingleton (⨁ j : ι, ZMod (p j ^ e j)) :=
    ⟨fun x y => DFinsupp.ext fun i => Subsingleton.elim _ _⟩
  have : Unique (⨁ j : ι, ZMod (p j ^ e j)) := uniqueOfSubsingleton 0
  exact ⟨(AddEquiv.prodUnique).trans (Finsupp.uniqueAddEquiv 0)⟩

/-- `⨁ ℤ/p^e` is finite. -/
private lemma finite_torsion [Fintype ι] (hp : ∀ i, (p i).Prime) : Finite (⨁ j : ι, ZMod (p j ^ e j)) := by
  have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  exact Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm

private lemma toMultiplicative_surjective {A : Type v} {B : Type w} [AddGroup A] [AddGroup B]
    {φ : A →+ B} (hφ : Function.Surjective φ) :
    Function.Surjective (AddMonoidHom.toMultiplicative φ) := by
  intro y
  obtain ⟨x, hx⟩ := hφ (Multiplicative.toAdd y)
  exact ⟨Multiplicative.ofAdd x, by simp [hx]⟩

end Structure

/-- A finitely generated residually finite group with the finite quotients of `ℤ` is `ℤ`. -/
private lemma mulEquivInt_of_sfq {G : Type u} [Group G] [Group.FG G] [Group.ResiduallyFinite G]
    (h : SameFiniteQuotients G (Multiplicative ℤ)) : Nonempty (G ≃* Multiplicative ℤ) := by
  let : CommGroup G := { (inferInstance : Group G) with mul_comm := comm_of_sfq_int h }
  have : AddGroup.FG (Additive G) := GroupFG.iff_add_fg.mp inferInstance
  obtain ⟨n, ι, _, p, hp, e, ⟨E⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod (Additive G)
  let E' := AddEquiv.toMultiplicativeRight E
  obtain hn | hn | hn : n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
  · -- rank 0: `G` would be finite
    subst hn
    exfalso
    have := finite_torsion (e := e) hp
    have : Finite G := Finite.of_equiv _ E'.symm.toEquiv
    exact not_finite_of_sfq_int h ‹_›
  · subst hn
    by_cases he : ∀ i, e i = 0
    · obtain ⟨ψ⟩ := addEquiv_int (p := p) he
      exact ⟨E'.trans (AddEquiv.toMultiplicative ψ)⟩
    · exfalso
      push Not at he
      obtain ⟨i, hi⟩ := he
      obtain ⟨φ, hφ⟩ := exists_surj_prime hp i hi
      have : Fact (1 < p i) := ⟨(hp i).one_lt⟩
      exact not_surj_prod_of_sfq_int h (p i)
        ((AddMonoidHom.toMultiplicative φ).comp E'.toMonoidHom)
        ((toMultiplicative_surjective hφ).comp E'.surjective)
  · -- rank ≥ 2: `G` maps onto `(ℤ/2)²`
    exfalso
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    obtain ⟨φ, hφ⟩ := exists_surj_two (n := m) (⨁ j : ι, ZMod (p j ^ e j))
    have : Fact (1 < 2) := ⟨by norm_num⟩
    exact not_surj_prod_of_sfq_int h 2
      ((AddMonoidHom.toMultiplicative φ).comp E'.toMonoidHom)
      ((toMultiplicative_surjective hφ).comp E'.surjective)

/-- §2: "The cases `r = 0, 1` follow by residual finiteness and abelianization." -/
theorem sec2_small_rank_proof {G : Type u} [Group G] [Group.FG G] [Group.ResiduallyFinite G]
    {α : Type v} [Finite α] (hα : Nat.card α ≤ 1) (h : SameFiniteQuotients G (FreeGroup α)) :
    Nonempty (G ≃* FreeGroup α) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hα with h0 | h1
  · have : IsEmpty α := by
      rcases Nat.card_eq_zero.mp h0 with h' | h'
      · exact h'
      · exact absurd ‹Finite α› (not_finite_iff_infinite.mpr h')
    have : Subsingleton G := subsingleton_of_sfq h
    have : Unique G := uniqueOfSubsingleton 1
    exact ⟨MulEquiv.ofUnique⟩
  · obtain ⟨hs, hne⟩ := Nat.card_eq_one_iff_unique.mp h1
    have : Unique α := uniqueOfSubsingleton (Classical.choice hne)
    let eα : FreeGroup α ≃* Multiplicative ℤ := FreeGroup.mulEquivIntOfUnique
    obtain ⟨E⟩ := mulEquivInt_of_sfq (sfq_congr h eα)
    exact ⟨E.trans eα.symm⟩

/-! ## `sec2_s_zero`: a generating `r`-tuple of `G` induces an isomorphism `F_r ≅ G` -/

section FreeSep

/-! Free groups are residually finite: a reduced word of length `n` acts nontrivially on
`Fin (n + 1)` (it moves `n` to `0`). -/

variable {α : Type*}

/-- Position `x` is the right end of a positive letter `a` (which then moves `x` to `x - 1`). -/
private def PosEdge (L : List (α × Bool)) (a : α) (x : ℕ) : Prop :=
  1 ≤ x ∧ L[x - 1]? = some (a, true)

/-- Position `x` is the left end of a negative letter `a` (which then moves `x` to `x + 1`). -/
private def NegEdge (L : List (α × Bool)) (a : α) (x : ℕ) : Prop :=
  L[x]? = some (a, false)

open Classical in
/-- The partial action of the generator `a` on positions. -/
private noncomputable def step (L : List (α × Bool)) (a : α) (x : ℕ) : ℕ :=
  if PosEdge L a x then x - 1 else x + 1

/-- The domain of the partial action of `a`. -/
private def Dom (L : List (α × Bool)) (a : α) (x : Fin (L.length + 1)) : Prop :=
  PosEdge L a x.val ∨ NegEdge L a x.val

private lemma reduced_adj {L : List (α × Bool)} (hL : FreeGroup.IsReduced L) {i : ℕ}
    {u v : α × Bool} (hu : L[i]? = some u) (hv : L[i + 1]? = some v) (h1 : u.1 = v.1) :
    u.2 = v.2 := by
  rw [FreeGroup.IsReduced, List.isChain_iff_getElem] at hL
  obtain ⟨hi1, rfl⟩ := List.getElem?_eq_some_iff.mp hv
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hu
  exact hL i hi1 h1

private lemma step_lt (L : List (α × Bool)) (a : α) (x : Fin (L.length + 1)) (hx : Dom L a x) :
    step L a x.val < L.length + 1 := by
  unfold step
  split_ifs with hp
  · omega
  · rcases hx with hx | hx
    · exact absurd hx hp
    · obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.mp hx
      omega

/-- The partial action of `a`, as a map out of its domain. -/
private noncomputable def stepFin (L : List (α × Bool)) (a : α) :
    {x // Dom L a x} → Fin (L.length + 1) :=
  fun x => ⟨step L a x.1.val, step_lt L a x.1 x.2⟩

private lemma stepFin_injective {L : List (α × Bool)} (hL : FreeGroup.IsReduced L) (a : α) :
    Function.Injective (stepFin L a) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  have hv : step L a x.val = step L a y.val := congrArg Fin.val hxy
  suffices hxy' : x.val = y.val from Subtype.ext (Fin.ext hxy')
  unfold step at hv
  split_ifs at hv with h1 h2 h2
  · obtain ⟨h1a, -⟩ := h1
    obtain ⟨h2a, -⟩ := h2
    omega
  · -- `x` positive end, `y` negative start: `y, y + 1` is the pair `a⁻¹ a`
    have hyN : NegEdge L a y.val := hy.resolve_left h2
    have hx' : L[y.val + 1]? = some (a, true) := by
      have : x.val - 1 = y.val + 1 := hv
      rw [← this]; exact h1.2
    exact absurd (reduced_adj hL hyN hx' rfl) (by simp)
  · have hxN : NegEdge L a x.val := hx.resolve_left h1
    have hy' : L[x.val + 1]? = some (a, true) := by
      have : y.val - 1 = x.val + 1 := hv.symm
      rw [← this]; exact h2.2
    exact absurd (reduced_adj hL hxN hy' rfl) (by simp)
  · omega

/-- The permutation of `Fin (n + 1)` attached to the generator `a`. -/
private noncomputable def sig {L : List (α × Bool)} (hL : FreeGroup.IsReduced L) (a : α) :
    Equiv.Perm (Fin (L.length + 1)) := by
  classical
  exact (Equiv.ofInjective (stepFin L a) (stepFin_injective hL a)).extendSubtype

private lemma sig_apply {L : List (α × Bool)} (hL : FreeGroup.IsReduced L) (a : α)
    (x : Fin (L.length + 1)) (hx : Dom L a x) : sig hL a x = stepFin L a ⟨x, hx⟩ := by
  classical
  unfold sig
  exact Equiv.extendSubtype_apply_of_mem _ x hx

private lemma sig_pos {L : List (α × Bool)} (hL : FreeGroup.IsReduced L) (a : α)
    (x : Fin (L.length + 1)) (j : ℕ) (hxj : x.val = j + 1) (hj : L[j]? = some (a, true)) :
    (sig hL a x).val = j := by
  have hP : PosEdge L a x.val := ⟨by omega, by rw [hxj, Nat.add_sub_cancel]; exact hj⟩
  rw [sig_apply hL a x (Or.inl hP)]
  show step L a x.val = j
  unfold step
  rw [ite_eq_left_of_eq_true _ _ (eq_true hP)]
  omega

private lemma sig_neg {L : List (α × Bool)} (hL : FreeGroup.IsReduced L) (a : α)
    (x : Fin (L.length + 1)) (hj : L[x.val]? = some (a, false)) :
    (sig hL a x).val = x.val + 1 := by
  have hnP : ¬ PosEdge L a x.val := by
    rintro ⟨h1, h2⟩
    have h3 : L[x.val - 1 + 1]? = some (a, false) := by
      rw [Nat.sub_add_cancel h1]; exact hj
    exact absurd (reduced_adj hL h2 h3 rfl) (by simp)
  rw [sig_apply hL a x (Or.inr hj)]
  show step L a x.val = x.val + 1
  unfold step
  simp [hnP]

/-- The suffix of the word starting at position `j` moves `n` to `j`. -/
private lemma prod_drop_apply {L : List (α × Bool)} (hL : FreeGroup.IsReduced L) :
    ∀ k j : ℕ, j + k = L.length →
      ((((L.drop j).map fun x => cond x.2 (sig hL x.1) (sig hL x.1)⁻¹).prod)
        (Fin.last L.length)).val = j := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have : L.drop j = [] := List.drop_eq_nil_of_le (by omega)
    rw [this]
    simp only [List.map_nil, List.prod_nil, Equiv.Perm.coe_one, id_eq, Fin.val_last]
    omega
  | succ k ih =>
    intro j hj
    have hjl : j < L.length := by omega
    rw [List.drop_eq_getElem_cons hjl, List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    have hy := ih (j + 1) (by omega)
    set y := (((L.drop (j + 1)).map fun x => cond x.2 (sig hL x.1) (sig hL x.1)⁻¹).prod)
      (Fin.last L.length) with hydef
    have hLj : L[j]? = some L[j] := List.getElem?_eq_getElem hjl
    generalize hab : L[j] = ab at hLj ⊢
    obtain ⟨a, b⟩ := ab
    cases b with
    | true =>
      exact sig_pos hL a y j hy hLj
    | false =>
      show ((sig hL a)⁻¹ y).val = j
      let z : Fin (L.length + 1) := ⟨j, by omega⟩
      have hz : sig hL a z = y := by
        apply Fin.ext
        rw [sig_neg hL a z hLj, hy]
      rw [← hz]
      show ((sig hL a).symm (sig hL a z)).val = j
      rw [Equiv.symm_apply_apply]

/-- Free groups are residually finite: every nontrivial element survives in a finite symmetric
group. -/
private lemma exists_perm_ne (w : FreeGroup α) (hw : w ≠ 1) :
    ∃ (m : ℕ) (φ : FreeGroup α →* Equiv.Perm (Fin m)), φ w ≠ 1 := by
  classical
  obtain ⟨L, hLw, hL⟩ : ∃ L : List (α × Bool), FreeGroup.mk L = w ∧ FreeGroup.IsReduced L :=
    ⟨w.toWord, FreeGroup.mk_toWord, FreeGroup.isReduced_toWord⟩
  refine ⟨L.length + 1, FreeGroup.lift (sig hL), fun h1 => ?_⟩
  have key := prod_drop_apply hL L.length 0 (by simp)
  have hlift : FreeGroup.lift (sig hL) w = ((L.drop 0).map
      fun x => cond x.2 (sig hL x.1) (sig hL x.1)⁻¹).prod := by
    rw [← hLw, FreeGroup.lift_mk, List.drop_zero]
  rw [← hlift, h1] at key
  simp only [Equiv.Perm.coe_one, id_eq, Fin.val_last] at key
  apply hw
  rw [← hLw, List.length_eq_zero_iff.mp key]
  rfl

end FreeSep

section Hopf

/-- Evaluation of all homomorphisms to `P`. -/
private def evalHom (Γ : Type*) [Group Γ] (P : Type*) [Group P] : Γ →* ((Γ →* P) → P) where
  toFun g ψ := ψ g
  map_one' := funext fun ψ => map_one ψ
  map_mul' a b := funext fun ψ => map_mul ψ a b

private lemma index_ker_eq_card {A : Type u} {B : Type v} [Group A] [Group B] (f : A →* B)
    (hf : Function.Surjective f) : f.ker.index = Nat.card B :=
  Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv

/-- If `π : F ↠ G` and `G` has the finite quotients of `F`, then every homomorphism from `F`
to a finite group `P` kills `ker π` (provided `Hom(F, P)` is finite). -/
private lemma ker_le_ker_eval {F : Type} {G : Type u} [Group F] [Group G] (P : Type) [Group P]
    [Finite P] [Finite (F →* P)] (π : F →* G) (hπ : Function.Surjective π)
    (h : SameFiniteQuotients G F) : ((evalHom G P).comp π).ker ≤ (evalHom F P).ker := by
  set evF := evalHom F P with hevF
  set evG := evalHom G P with hevG
  obtain ⟨τ, hτ⟩ := (h evF.range).mpr ⟨evF.rangeRestrict, evF.rangeRestrict_surjective⟩
  have h1 : evF.ker ≤ (evG.comp π).ker := by
    intro f hf
    rw [MonoidHom.mem_ker] at hf ⊢
    funext ψ
    have := congrFun hf (ψ.comp π)
    simpa [evF, evG, evalHom] using this
  have h2 : evG.ker ≤ τ.ker := by
    intro g hg
    rw [MonoidHom.mem_ker] at hg ⊢
    apply Subtype.ext
    funext χ
    exact congrFun hg ((Pi.evalMonoidHom (fun _ => P) χ).comp (evF.range.subtype.comp τ))
  have eF : evF.ker.index = Nat.card evF.range := by
    rw [← MonoidHom.ker_rangeRestrict]
    exact index_ker_eq_card _ evF.rangeRestrict_surjective
  have eτ : τ.ker.index = Nat.card evF.range := index_ker_eq_card τ hτ
  have eG : (evG.comp π).ker.index = evG.ker.index := by
    rw [← MonoidHom.comap_ker]
    exact Subgroup.index_comap_of_surjective _ hπ
  have d1 : (evG.comp π).ker.index ∣ evF.ker.index := Subgroup.index_dvd_of_le h1
  have d2 : τ.ker.index ∣ evG.ker.index := Subgroup.index_dvd_of_le h2
  have heq : evF.ker.index = (evG.comp π).ker.index :=
    Nat.dvd_antisymm (by rw [eF, ← eτ, eG]; exact d2) d1
  have hpos : 0 < evF.ker.index := by
    rw [eF]
    have : Nonempty evF.range := ⟨1⟩
    exact Nat.card_pos
  have hrel := Subgroup.relIndex_mul_index h1
  rw [← heq] at hrel
  have hone : evF.ker.relIndex (evG.comp π).ker = 1 :=
    Nat.eq_of_mul_eq_mul_right hpos (by rw [one_mul]; exact hrel)
  exact Subgroup.relIndex_eq_one.mp hone

end Hopf

/-- §3: "If `s = 0` the map `F_r → G` is an isomorphism": if `r` elements generate `G` and `G` has
the same finite quotients as `F_r`, the induced map `F_r → G` is bijective. -/
private theorem sec2_s_zero_via_permutations {G : Type u} [Group G] {r : ℕ} (x : Fin r → G)
    (hx : Subgroup.closure (Set.range x) = ⊤) (h : SameFiniteQuotients G (FreeGroup (Fin r))) :
    Function.Bijective (FreeGroup.lift x) := by
  have hsurj : Function.Surjective (FreeGroup.lift x) := by
    rw [← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure, hx]
  refine ⟨?_, hsurj⟩
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hne
  obtain ⟨m, φ, hφ⟩ := exists_perm_ne w hne
  have : Finite (FreeGroup (Fin r) →* Equiv.Perm (Fin m)) := Finite.of_equiv _ FreeGroup.lift
  have hker := ker_le_ker_eval (Equiv.Perm (Fin m)) (FreeGroup.lift x) hsurj h
  have hw' : w ∈ ((evalHom G (Equiv.Perm (Fin m))).comp (FreeGroup.lift x)).ker := by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hw, map_one]
  have := congrFun (MonoidHom.mem_ker.mp (hker hw')) φ
  exact hφ this

end PRF
