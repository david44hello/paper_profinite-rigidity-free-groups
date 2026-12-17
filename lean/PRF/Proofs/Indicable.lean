-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PRF.Defs
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Data.Nat.Prime.Infinite

/-!
# §2: residually-`p` groups (for all `p`) are torsion-free and indicable

Proof of the row `sec2_torsionFree_indicable` of `PRF.Paper.Statements`.

* Torsion-free: if `g ≠ 1` had finite order `n`, pick a prime `p > n`; a map to a finite
  `p`-group keeping `g` nontrivial sends it to an element of order `p ^ k ∣ n`, `k ≥ 1`.
* Indicable: for `C` finitely generated and nontrivial, `Abelianization C` is infinite (it
  surjects onto a nontrivial finite `p`-group abelianization for every prime `p`), and a
  finitely generated infinite abelian group surjects onto `ℤ` (structure theorem).
-/

@[expose] public section

namespace PRF

universe u

/-- Torsion-freeness of a group that is residually `p` for every prime `p`. -/
private lemma torsionFree_of_residuallyP {G : Type u} [Group G]
    (h : ∀ p : ℕ, p.Prime → ResiduallyP p G) (g : G) (hg : g ≠ 1) : orderOf g = 0 := by
  by_contra hn
  obtain ⟨p, hpn, hp⟩ := Nat.exists_infinite_primes (orderOf g + 1)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨Q, _, _, hQ, f, hf⟩ := h p hp g hg
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hQ) (f g)
  have hdvd : orderOf (f g) ∣ orderOf g := orderOf_map_dvd f g
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, orderOf_eq_one_iff] at hk
    exact hf hk
  have hpdvd : p ∣ orderOf g := (dvd_pow_self p hk0).trans (hk ▸ hdvd)
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hpdvd
  omega

/-- The canonical map to the abelianization is surjective. -/
private lemma abelianization_of_surjective (H : Type*) [Group H] :
    Function.Surjective (Abelianization.of : H →* Abelianization H) := by
  intro y
  obtain ⟨r, rfl⟩ := Quot.exists_rep y
  exact ⟨r, (Abelianization.mk_eq_of r).symm⟩

/-- A nontrivial finite `p`-group has nontrivial abelianization. -/
private lemma nontrivial_abelianization_of_pGroup {R : Type*} [Group R] [Finite R]
    [Nontrivial R] {p : ℕ} [Fact p.Prime] (hR : IsPGroup p R) :
    Nontrivial (Abelianization R) := by
  have := hR.isNilpotent
  have hlt : commutator R < ⊤ := Group.IsSolvable.commutator_lt_top_of_nontrivial R
  obtain ⟨r, -, hr⟩ := IsConcreteLE.exists_of_lt hlt
  refine ⟨⟨Abelianization.of r, 1, fun hEq => hr ?_⟩⟩
  have hker : r ∈ (Abelianization.of : R →* Abelianization R).ker := MonoidHom.mem_ker.mpr hEq
  rwa [Abelianization.ker_of] at hker

/-- The abelianization of a nontrivial subgroup of a group that is residually `p` for every
prime `p` is infinite. -/
private lemma abelianization_infinite {G : Type u} [Group G]
    (h : ∀ p : ℕ, p.Prime → ResiduallyP p G) (C : Subgroup G) (hC : C ≠ ⊥) :
    Infinite (Abelianization C) := by
  rw [← not_finite_iff_infinite]
  intro hfin
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (Nat.card (Abelianization C) + 1)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, hc⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hC
  have hc' : (c : G) ≠ 1 := by simpa using hc
  obtain ⟨Q, _, _, hQ, f, hf⟩ := h p hp (c : G) hc'
  obtain ⟨ψ, hψ⟩ : ∃ ψ : C →* Q, ψ c ≠ 1 := ⟨f.comp C.subtype, hf⟩
  have hRp : IsPGroup p ψ.range := hQ.to_subgroup ψ.range
  have : Nontrivial ψ.range := by
    refine ⟨⟨⟨ψ c, ⟨c, rfl⟩⟩, 1, fun hEq => hψ ?_⟩⟩
    exact congrArg Subtype.val hEq
  have hsurj : Function.Surjective (Abelianization.map ψ.rangeRestrict) := by
    intro y
    obtain ⟨r, rfl⟩ := abelianization_of_surjective ψ.range y
    obtain ⟨x, rfl⟩ := ψ.rangeRestrict_surjective r
    exact ⟨Abelianization.of x, Abelianization.map_of _ x⟩
  have : Finite (Abelianization ψ.range) :=
    Finite.of_surjective _ (abelianization_of_surjective ψ.range)
  have hAbp : IsPGroup p (Abelianization ψ.range) :=
    hRp.of_surjective Abelianization.of (abelianization_of_surjective ψ.range)
  have := nontrivial_abelianization_of_pGroup hRp
  obtain ⟨n, hn, hcard⟩ := hAbp.nontrivial_iff_card.mp inferInstance
  have hle : Nat.card (Abelianization ψ.range) ≤ Nat.card (Abelianization C) :=
    Nat.card_le_card_of_surjective _ hsurj
  have hpn : p ≤ p ^ n := Nat.le_self_pow hn.ne' p
  omega

/-- A finitely generated infinite abelian group surjects onto `ℤ`. -/
private lemma exists_surj_int_of_infinite (M : Type*) [AddCommGroup M] [AddGroup.FG M]
    [Infinite M] : ∃ g : M →+ ℤ, Function.Surjective g := by
  obtain ⟨n, ι, _, p, hp, e, ⟨φ⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod M
  rcases n with _ | n
  · exfalso
    have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
    have : Finite (DirectSum ι fun i => ZMod (p i ^ e i)) :=
      Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
    have : Subsingleton (Fin 0 →₀ ℤ) := ⟨fun a b => Finsupp.ext fun i => i.elim0⟩
    have : Finite (Fin 0 →₀ ℤ) := Finite.of_subsingleton
    have : Finite M := Finite.of_equiv _ φ.symm.toEquiv
    exact not_finite M
  · refine ⟨(Finsupp.applyAddHom (0 : Fin (n + 1))).comp
        ((AddMonoidHom.fst _ _).comp φ.toAddMonoidHom), fun z => ?_⟩
    refine ⟨φ.symm (Finsupp.single 0 z, 0), ?_⟩
    simp

/-- §2: a group that is residually `p` for every prime `p` is torsion-free and every finitely
generated nontrivial subgroup surjects onto `ℤ` (is indicable). -/
theorem sec2_torsionFree_indicable_proof {G : Type u} [Group G]
    (h : ∀ p : ℕ, p.Prime → ResiduallyP p G) :
    (∀ g : G, g ≠ 1 → orderOf g = 0) ∧
      ∀ C : Subgroup G, C.FG → C ≠ ⊥ → ∃ f : C →* Multiplicative ℤ, Function.Surjective f := by
  refine ⟨torsionFree_of_residuallyP h, fun C hfg hC => ?_⟩
  have : Group.FG C := (Group.fg_iff_subgroup_fg C).mpr hfg
  have : Group.FG (Abelianization C) := Group.fg_of_surjective (abelianization_of_surjective C)
  have : AddGroup.FG (Additive (Abelianization C)) := GroupFG.iff_add_fg.mp inferInstance
  have : Infinite (Additive (Abelianization C)) := abelianization_infinite h C hC
  obtain ⟨g, hg⟩ := exists_surj_int_of_infinite (Additive (Abelianization C))
  refine ⟨{ toFun := fun c => Multiplicative.ofAdd (g (Additive.ofMul (Abelianization.of c)))
            map_one' := by simp
            map_mul' := fun a b => by simp }, ?_⟩
  intro z
  obtain ⟨x, hx⟩ := hg (Multiplicative.toAdd z)
  obtain ⟨c, hc⟩ := abelianization_of_surjective C (Additive.toMul x)
  refine ⟨c, ?_⟩
  change Multiplicative.ofAdd (g (Additive.ofMul (Abelianization.of c))) = z
  rw [hc, ofMul_toMul, hx, ofAdd_toAdd]

end PRF
