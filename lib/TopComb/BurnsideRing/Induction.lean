module

public import TopComb.BurnsideRing.Functoriality

/-!
# Induction `A(H) → A(G)` for finite groups

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV(2.14), for finite groups: for a
subgroup `H ≤ G`, `X ↦ G ×_H X` induces an additive homomorphism `e^G_H : A(H) → A(G)`.

* `IndGSet H X = G ×_H X`, the quotient of `G × X` by `(g, x) ~ (gh⁻¹, hx)`, a `G`-set.
* `card_fixedPointsSet_indGSet`: the fixed point formula of the book's proof,
  `|(G ×_H X)^K| = Σ_{gH ∈ (G/H)^K} |X^{g⁻¹Kg}|`.
* `BurnsideRing.ind H : A(H) →+ A(G)` with `ind H [X] = [G ×_H X]` (`ind_classOf`).
-/

@[expose] public section

noncomputable section

open MulAction
open scoped Pointwise

namespace TopComb

variable {G : Type*} [Group G] (H : Subgroup G) (X : Type*) [MulAction H X]

/-- The relation `(g, x) ~ (gh⁻¹, hx)` on `G × X`. -/
def indSetoid : Setoid (G × X) where
  r p q := ∃ h : H, q.1 = p.1 * (h : G)⁻¹ ∧ q.2 = h • p.2
  iseqv :=
    { refl := fun p => ⟨1, by simp, by simp⟩
      symm := fun ⟨h, h1, h2⟩ => ⟨h⁻¹, by simp [h1], by simp [h2]⟩
      trans := fun ⟨h, h1, h2⟩ ⟨k, k1, k2⟩ => ⟨k * h, by simp [k1, h1, mul_assoc],
        by simp [k2, h2, mul_smul]⟩ }

/-- The induced `G`-set `G ×_H X`. -/
def IndGSet : Type _ := Quotient (indSetoid H X)

namespace IndGSet

variable {H X}

/-- The class `[g, x]` in `G ×_H X`. -/
def mk (g : G) (x : X) : IndGSet H X := Quotient.mk (indSetoid H X) (g, x)

lemma mk_surjective (y : IndGSet H X) : ∃ g x, (mk g x : IndGSet H X) = y := by
  induction y using Quotient.ind with | _ p => exact ⟨p.1, p.2, rfl⟩

lemma mk_mul (g : G) (h : H) (x : X) : (mk (g * h) x : IndGSet H X) = mk g (h • x) :=
  Quotient.sound ⟨h, by simp, rfl⟩

lemma eq_of_mk_eq {g : G} {x x' : X} (h : (mk g x : IndGSet H X) = mk g x') : x = x' := by
  obtain ⟨k, h1, h2⟩ := Quotient.exact h
  have hk : k = 1 := by
    have : (k : G)⁻¹ = 1 := by simpa using h1.symm
    exact Subtype.ext (inv_eq_one.mp this)
  rw [hk, one_smul] at h2
  exact h2.symm

instance : MulAction G (IndGSet H X) where
  smul a := Quotient.map (fun p => (a * p.1, p.2)) fun _ _ ⟨h, h1, h2⟩ =>
    ⟨h, by simp [h1, mul_assoc], h2⟩
  one_smul y := by
    induction y using Quotient.ind with | _ p =>
    exact congrArg (Quotient.mk _) (Prod.ext (one_mul _) rfl)
  mul_smul a b y := by
    induction y using Quotient.ind with | _ p =>
    exact congrArg (Quotient.mk _) (Prod.ext (mul_assoc _ _ _) rfl)

lemma smul_mk (a g : G) (x : X) : a • (mk g x : IndGSet H X) = mk (a * g) x := rfl

instance [Finite G] [Finite X] : Finite (IndGSet H X) :=
  inferInstanceAs (Finite (Quotient (indSetoid H X)))

/-- The projection `G ×_H X → G/H`. -/
def proj : IndGSet H X → G ⧸ H :=
  Quotient.lift (fun p => (p.1 : G ⧸ H)) fun _ _ ⟨h, h1, _⟩ => by
    rw [h1, QuotientGroup.eq]
    simp

lemma proj_mk (g : G) (x : X) : proj (mk g x : IndGSet H X) = (g : G ⧸ H) := rfl

lemma proj_smul (a : G) (y : IndGSet H X) : proj (a • y) = a • proj y := by
  obtain ⟨g, x, rfl⟩ := mk_surjective y
  rfl

end IndGSet

/-- The subgroup `g⁻¹Kg ∩ H` of `H` at a coset `c = gH`, `g` the chosen representative. -/
def conjInter (K : Subgroup G) (c : G ⧸ H) : Subgroup H :=
  (MulAut.conj (c.out)⁻¹ • K).subgroupOf H

lemma mem_conjInter {K : Subgroup G} {c : G ⧸ H} {h : H} :
    h ∈ conjInter H K c ↔ c.out * (h : G) * (c.out)⁻¹ ∈ K := by
  rw [conjInter, Subgroup.mem_subgroupOf, mem_conj_smul_iff, inv_inv]

lemma out_inv_mul_mem {K : Subgroup G} {c : G ⧸ H} (hc : c ∈ fixedPointsSet K (G ⧸ H))
    {k : G} (hk : k ∈ K) : (c.out)⁻¹ * k * c.out ∈ H := by
  have h1 : k • c = c := hc k hk
  rw [← QuotientGroup.out_eq' c] at h1
  change ((k * c.out : G) : G ⧸ H) = (c.out : G ⧸ H) at h1
  rw [QuotientGroup.eq] at h1
  simpa [mul_assoc] using H.inv_mem h1

/-- **The fixed point formula of IV(2.14)**: `(G ×_H X)^K ≅ ⊔_{gH ∈ (G/H)^K} X^{g⁻¹Kg}`. -/
def fixedIndEquiv (K : Subgroup G) :
    (Σ c : fixedPointsSet K (G ⧸ H), fixedPointsSet (conjInter H K c.1) X) ≃
      fixedPointsSet K (IndGSet H X) := by
  refine Equiv.ofBijective (fun p => ⟨IndGSet.mk p.1.1.out p.2.1, fun k hk => ?_⟩) ⟨?_, ?_⟩
  · set c := p.1.1
    have h₀ : (c.out)⁻¹ * k * c.out ∈ H := out_inv_mul_mem H p.1.2 hk
    have hmem : (⟨_, h₀⟩ : H) ∈ conjInter H K c := by
      rw [mem_conjInter]
      simpa [mul_assoc] using hk
    change IndGSet.mk (k * c.out) p.2.1 = IndGSet.mk c.out p.2.1
    have : k * c.out = c.out * ((⟨_, h₀⟩ : H) : G) := by simp [mul_assoc]
    rw [this, IndGSet.mk_mul, p.2.2 _ hmem]
  · rintro ⟨⟨c, hc⟩, x, hx⟩ ⟨⟨c', hc'⟩, x', hx'⟩ h
    have h1 : IndGSet.mk c.out x = IndGSet.mk c'.out x' := congrArg Subtype.val h
    have hcc : c = c' := by
      have := congrArg IndGSet.proj h1
      rwa [IndGSet.proj_mk, IndGSet.proj_mk, QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
    subst hcc
    have := IndGSet.eq_of_mk_eq h1
    subst this
    rfl
  · rintro ⟨y, hy⟩
    obtain ⟨g, x, rfl⟩ := IndGSet.mk_surjective y
    have hc : ((g : G) : G ⧸ H) ∈ fixedPointsSet K (G ⧸ H) := fun k hk => by
      have := congrArg IndGSet.proj (hy k hk)
      rwa [IndGSet.proj_smul, IndGSet.proj_mk] at this
    obtain ⟨h₁, hh₁⟩ := QuotientGroup.mk_out_eq_mul H g
    have heq : (IndGSet.mk g x : IndGSet H X) = IndGSet.mk (((g : G) : G ⧸ H).out) (h₁⁻¹ • x) := by
      rw [hh₁, IndGSet.mk_mul, smul_inv_smul]
    refine ⟨⟨⟨_, hc⟩, h₁⁻¹ • x, fun h hh => ?_⟩, Subtype.ext heq.symm⟩
    set c : G ⧸ H := ((g : G) : G ⧸ H)
    have hk : c.out * (h : G) * (c.out)⁻¹ ∈ K := (mem_conjInter H).mp hh
    have hfix := hy _ hk
    rw [heq, IndGSet.smul_mk] at hfix
    have : c.out * (h : G) * (c.out)⁻¹ * c.out = c.out * (h : G) := by simp [mul_assoc]
    rw [this, IndGSet.mk_mul] at hfix
    exact IndGSet.eq_of_mk_eq hfix

theorem card_fixedPointsSet_indGSet [Finite G] [Finite X] (K : Subgroup G)
    [Fintype (fixedPointsSet K (G ⧸ H))] :
    Nat.card (fixedPointsSet K (IndGSet H X)) =
      ∑ c : fixedPointsSet K (G ⧸ H), Nat.card (fixedPointsSet (conjInter H K c.1) X) := by
  rw [← Nat.card_congr (fixedIndEquiv H X K), Nat.card_sigma]

namespace BurnsideRing

variable [Finite G]

/-- The additive map `x ↦ Σ_{gH ∈ (G/H)^K} φ_{g⁻¹Kg}(x)` on `A(H)`. -/
def indMark (K : Subgroup G) : BurnsideRing H →+ ℤ :=
  haveI := Fintype.ofFinite (fixedPointsSet K (G ⧸ H))
  { toFun := fun x => ∑ c : fixedPointsSet K (G ⧸ H), mark (conjInter H K c.1) x
    map_zero' := by simp only [map_zero, Finset.sum_const_zero]
    map_add' := fun a b => by simp only [map_add, Finset.sum_add_distrib] }

lemma indMark_classOf (K : Subgroup G) (Y : Type*) [MulAction H Y] [Finite Y] :
    indMark H K (classOf Y) = Nat.card (fixedPointsSet K (IndGSet H Y)) := by
  have := Fintype.ofFinite (fixedPointsSet K (G ⧸ H))
  rw [card_fixedPointsSet_indGSet, Nat.cast_sum]
  refine @Fintype.sum_equiv _ _ _ (Fintype.ofFinite _) _ _ (Equiv.refl _) _ _ fun c => ?_
  exact mark_classOf _ Y

/-- **IV(2.14)** for finite groups: induction `e^G_H : A(H) → A(G)`, `[X] ↦ [G ×_H X]`. -/
def ind : BurnsideRing H →+ BurnsideRing G :=
  lift fun o => classOf (IndGSet H (H ⧸ o.out))

/-- The marks of an induced element: `φ_K(e^G_H x) = Σ_{gH ∈ (G/H)^K} φ_{g⁻¹Kg}(x)`. -/
theorem mark_ind (K : Subgroup G) (x : BurnsideRing H) : mark K (ind H x) = indMark H K x := by
  have h : (mark K).toAddMonoidHom.comp (ind H) = indMark H K := addHom_ext fun o => by
    rw [AddMonoidHom.comp_apply, ind, lift_orbitClass, ← OrbitType.mk_out o,
      ← classOf_quotient, OrbitType.mk_out, indMark_classOf]
    exact mark_classOf K _
  exact DFunLike.congr_fun h x

/-- Induction sends `[X]` to `[G ×_H X]`. -/
theorem ind_classOf (Y : Type*) [MulAction H Y] [Finite Y] :
    ind H (classOf Y) = classOf (IndGSet H Y) :=
  ext_mark fun K => by rw [mark_ind, indMark_classOf, mark_classOf]

end BurnsideRing

end TopComb

end
