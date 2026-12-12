module

public import TopComb.Cohomology.ModTwo.CrossDetection
public import TopComb.Cohomology.ModTwo.BinomialCupPower
public import TopComb.Index.Products.Hopf
public import TopComb.Index.Height

@[expose] public section

/-!
# Hopf's theorem for free `ℤ/2`-spaces of heights at least `p` and `q`

`Products.exists_zero_of_heights` and `hopf_heights` assume exact cup-heights. For two factors
an upper bound on the heights is not needed: if `ht X ≥ p`, `ht Y ≥ q` and `p`, `q` have disjoint
binary digits, every continuous map `X × Y → ℝ^{p+q}` odd in each variable has a zero
(`hopf_heightGE`).

* `Height.binomial_mono_ne_zero`: if `aᵖ ≠ 0` on `X`, `b^q ≠ 0` on `Y` and `C(p+q, p)` is odd, then
  `(pr₁^* a + pr₂^* b)^{p+q} ≠ 0` on `X × Y`. The proof evaluates the binomial expansion on the
  homology cross product of classes detecting `aᵖ` and `b^q`
  (`TopCat.exists_singularKronecker_singularCup_detect`); only the term `pr₁^* aᵖ ⌣ pr₂^* b^q`
  survives.
* `Products.exists_zero_of_prod_charClass_ne_zero`: the cover argument of
  `Products.exists_zero_of_heights`, with the nonvanishing of the product of character classes
  as hypothesis.
* `hopf_heightGE`: the two-factor theorem. With `Y = S^q` it is the obstruction used in Lemma 5.2
  of arXiv:2010.11996.
-/

noncomputable section
namespace TopComb.Height
open CategoryTheory MonoidalCategory AlgebraicTopology TauCeti
open TopComb.Postnikov (pull)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A monomial in two degree-one actions applied to the unit. -/
theorem cupAction_pow_mul_pow_oneTotal {m j n : ℕ} (h : m + j = n) (A B : H X 1) :
    (cupAction A ^ m * cupAction B ^ j) (oneTotal X) =
      DirectSum.of (graded X) n (cup h (mono A m) (mono B j)) := by
  rw [end_mul_apply, ← cupAction_mono, ← cupAction_mono, oneTotal,
    cupAction_of (add_zero j) _ _, cup_one_right, cupAction_of h]

/-- **The binomial theorem for heights at least `p` and `q`.** If `aᵖ ≠ 0` on `X`, `b^q ≠ 0` on
`Y` and `C(p+q, p)` is odd, then `(pr₁^* a + pr₂^* b)^{p+q} ≠ 0` on `X × Y`. The cross product of
homology classes detecting `aᵖ` and `b^q` pairs to zero with every other term of the binomial
expansion. -/
theorem binomial_mono_ne_zero (a : H X 1) (b : H Y 1) {p q : ℕ}
    (ha : mono a p ≠ 0) (hb : mono b q ≠ 0) (hodd : Odd ((p+q).choose p)) :
    mono (pull (ContinuousMap.fst : C(X×Y,X)) R 1 a +
      pull (ContinuousMap.snd : C(X×Y,Y)) R 1 b) (p+q) ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_kronecker_ne_zero _ ha
  obtain ⟨y, hy⟩ := exists_kronecker_ne_zero _ hb
  obtain ⟨z, hz, hz'⟩ := TopCat.exists_singularKronecker_singularCup_detect (k := F)
    (TopCat.of X) (TopCat.of Y) (rfl : p + q = p + q) x y
  let κ : H (X × Y) (p + q) →+ F :=
    { toFun := fun c => (TopCat.of (X × Y)).singularKronecker F (p + q) c z
      map_zero' := by rw [map_zero]; rfl
      map_add' := fun c c' => by rw [map_add]; rfl }
  -- The terms of the binomial expansion.
  have hterm (m : ℕ) (hm : m ≤ p + q) :
      κ (cup (Nat.add_sub_cancel' hm) (mono (pull (ContinuousMap.fst : C(X×Y,X)) R 1 a) m)
        (mono (pull (ContinuousMap.snd : C(X×Y,Y)) R 1 b) (p + q - m))) =
        if m = p then (TopCat.of X).singularKronecker F p (mono a p) x *
          (TopCat.of Y).singularKronecker F q (mono b q) y else 0 := by
    rw [← pull_mono, ← pull_mono]
    simp only [κ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    split_ifs with hmp
    · subst hmp
      have key : ∀ j (hj : j = q) (h : m + j = m + q), (TopCat.of (X × Y)).singularKronecker F
          (m + q) (cup h (pull (ContinuousMap.fst : C(X×Y,X)) R m (mono a m))
            (pull (ContinuousMap.snd : C(X×Y,Y)) R j (mono b j))) z =
          (TopCat.of X).singularKronecker F m (mono a m) x *
            (TopCat.of Y).singularKronecker F q (mono b q) y := by
        rintro j rfl h
        exact hz (mono a m) (mono b j)
      exact key _ (by omega) _
    · exact hz' m (p + q - m) (Nat.add_sub_cancel' hm) (Ne.symm hmp) (mono a m) (mono b (p + q - m))
  intro h0
  have hP : ((cupAction (pull (ContinuousMap.fst : C(X×Y,X)) R 1 a) +
      cupAction (pull (ContinuousMap.snd : C(X×Y,Y)) R 1 b)) ^ (p + q)) (oneTotal (X × Y)) = 0 := by
    rw [← cupAction_add, ← cupAction_mono, oneTotal, cupAction_of (add_zero (p + q)), cup_one_right,
      h0, map_zero]
  rw [(cupAction_commute _ _).add_pow] at hP
  have hsum_apply (s : Finset ℕ) (f : ℕ → AddMonoid.End (Total (X × Y))) (t : Total (X × Y)) :
      (∑ i ∈ s, f i) t = ∑ i ∈ s, f i t := by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; rfl
  rw [hsum_apply] at hP
  have hcomp := congrArg (fun t : Total (X × Y) => κ (t (p + q))) hP
  simp only [DirectSum.zero_apply, map_zero] at hcomp
  rw [DirectSum.sum_apply, map_sum] at hcomp
  rw [Finset.sum_congr rfl (fun m hm => by
    rw [end_mul_apply, AddMonoid.End.natCast_apply, map_nsmul,
      cupAction_pow_mul_pow_oneTotal (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp
        (Finset.mem_range.mp hm))), DFinsupp.smul_apply, DirectSum.of_eq_same, map_nsmul,
      hterm m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]),
] at hcomp
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_range,
    show p < p + q + 1 by omega, ite_true] at hcomp
  rw [nsmul_eq_mul] at hcomp
  have hc : ((p + q).choose p : F) = 1 := by
    obtain ⟨t, ht⟩ := hodd
    rw [ht]
    push_cast
    rw [show (2 : F) = 0 by decide]
    ring
  rw [hc, one_mul] at hcomp
  exact mul_ne_zero hx hy hcomp

end TopComb.Height

namespace TopComb.Products

open Height Height.DoubleCover TopologicalSpace

/-- The cover argument of `exists_zero_of_heights`: if the product of the character classes is
nonzero on the product of the bases, every equivariant map to `ℝ^N` has a zero. -/
theorem exists_zero_of_prod_charClass_ne_zero {k N : ℕ} {E B : Fin k → Type}
    [∀ i, TopologicalSpace (E i)] [∀ i, TopologicalSpace (B i)] [∀ i, MulAction ℤˣ (E i)]
    {p : ∀ i, C(E i, B i)} (hp : ∀ i, IsQuotientCoveringMap (p i) ℤˣ)
    (χ : Fin N → Finset (Fin k)) (hne : prod (fun j => charClass hp (χ j)) ≠ 0)
    (F : (∀ i, E i) → Fin N → ℝ) (hF : Continuous F)
    (heq : ∀ x i j, F (Function.update x i ((-1 : ℤˣ) • x i)) j =
      (if i ∈ χ j then -1 else 1) * F x j) :
    ∃ x, F x = 0 := by
  by_contra! hno
  let S (j : Fin N) : Set (∀ i, E i) := {x | F x j ≠ 0}
  let U (j : Fin N) : Opens (∀ i, B i) :=
    ⟨piProj p '' S j, isOpenMap_piProj hp _
      (isOpen_ne_fun ((continuous_apply j).comp hF) continuous_const)⟩
  have hc : ∀ b, ∃ j, b ∈ U j := by
    intro b
    obtain ⟨x, rfl⟩ := surjective_piProj hp b
    obtain ⟨j, hj⟩ : ∃ j, F x j ≠ 0 := by
      by_contra! h0
      exact hno x (funext h0)
    exact ⟨j, x, hj, rfl⟩
  have hres (j : Fin N) : res (U j : Set (∀ i, B i)) (charClass hp (χ j)) = 0 := by
    refine res_charClass_eq_zero hp (χ j) (fun x => F x j) ((continuous_apply j).comp hF)
      (fun x i => heq x i j) _ fun x hx => ?_
    obtain ⟨y, hy, hyx⟩ := hx
    exact (eq_of_piProj_eq hp (S j) (fun _ => ()) (fun z i hz => by
      change F (flip z i) j ≠ 0
      rw [heq]
      exact mul_ne_zero (by split_ifs <;> norm_num) hz) (fun _ _ _ => rfl) hyx.symm hy).1
  exact hne (prod_zero_of_cover _ U hc hres)

end TopComb.Products

namespace TopComb

open Height Height.DoubleCover
open TopComb.Postnikov (pull)

namespace Products

/-- The family `(X, Y)` indexed by `Fin 2`. -/
abbrev pairFam (X Y : Type) : Fin 2 → Type := Fin.cases X (fun _ => Y)

/-- The topologies of the family `(X, Y)`. -/
@[reducible] def pairTop (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    ∀ i, TopologicalSpace (pairFam X Y i) :=
  Fin.cases (motive := fun i => TopologicalSpace (pairFam X Y i)) ‹_› (fun _ => ‹_›)

/-- The `ℤˣ`-actions of the family `(X, Y)`. -/
@[reducible] def pairAct (X Y : Type) [MulAction ℤˣ X] [MulAction ℤˣ Y] :
    ∀ i, MulAction ℤˣ (pairFam X Y i) :=
  Fin.cases (motive := fun i => MulAction ℤˣ (pairFam X Y i)) ‹_› (fun _ => ‹_›)

end Products

open Products

/-- The product of a family of constant degree-one classes is a power. -/
theorem prod_const_eq_mono {Z : Type} [TopologicalSpace Z] (c : H Z 1) (N : ℕ) :
    prod (fun _ : Fin N => c) = mono c N := by
  apply cupAction_injective N
  rw [cupAction_prod, cupAction_mono, List.ofFn_const, List.prod_replicate]

/-- A height at least `p` gives a nonzero `p`-th power of `w₁`, including `p = 0`. -/
theorem Z2.HeightGE.mono_ne_zero {X : Type} [TopologicalSpace X] [MulAction ℤˣ X] {p : ℕ}
    (h : Z2.HeightGE X p) : Height.mono (w₁ h.isQuotientCoveringMap) p ≠ 0 := by
  obtain ⟨hp, hne, hpow⟩ := h
  cases p with
  | zero =>
    have : Nonempty (Z2.Orbits X) := hne.map (Z2.orbitMap X)
    exact Height.one_ne_zero
  | succ j => exact hpow j (by omega)

/-- **Hopf's theorem for heights at least `p` and `q`.** Let `X`, `Y` be free `ℤ/2`-spaces with
`ht X ≥ p` and `ht Y ≥ q`, where `p` and `q` have disjoint binary digits. Every continuous map
`X × Y → ℝ^{p+q}` that is odd in each variable has a zero. -/
theorem hopf_heightGE {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction ℤˣ X] [MulAction ℤˣ Y] {p q : ℕ} (hX : Z2.HeightGE X p) (hY : Z2.HeightGE Y q)
    (hbits : DisjointBits p q) (F : X × Y → EuclideanSpace ℝ (Fin (p+q))) (hF : Continuous F)
    (hl : ∀ x y, F ((-1 : ℤˣ) • x, y) = -F (x, y))
    (hr : ∀ x y, F (x, (-1 : ℤˣ) • y) = -F (x, y)) : ∃ z, F z = 0 := by
  let _ := pairTop X Y
  let _ := pairAct X Y
  let hp : ∀ i, IsQuotientCoveringMap (Z2.orbitMap (pairFam X Y i)) ℤˣ :=
    Fin.cases (motive := fun i => IsQuotientCoveringMap (Z2.orbitMap (pairFam X Y i)) ℤˣ)
      hX.isQuotientCoveringMap (fun _ => hY.isQuotientCoveringMap)
  let G (w : ∀ i, pairFam X Y i) : Fin (p+q) → ℝ := fun j => F (w 0, w 1) j
  have hG : Continuous G := continuous_pi fun j =>
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp
      (hF.comp ((continuous_apply 0).prodMk (continuous_apply 1)))
  -- The product of the character classes is the `(p+q)`-th power of `w₁ ⊗ 1 + 1 ⊗ w₁`.
  let φ : C(Z2.Orbits X × Z2.Orbits Y, ∀ i, Z2.Orbits (pairFam X Y i)) :=
    ⟨fun z => Fin.cases (motive := fun i => Z2.Orbits (pairFam X Y i)) z.1 (fun _ => z.2),
      continuous_pi (Fin.cases continuous_fst (fun _ => continuous_snd))⟩
  have hne : prod (fun _ : Fin (p+q) => charClass hp Finset.univ) ≠ 0 := by
    rw [prod_const_eq_mono]
    intro h0
    have h1 := congrArg (pull φ R (p+q)) h0
    rw [pull_mono, map_zero, charClass, map_sum, Fin.sum_univ_two] at h1
    simp only [← Postnikov.pull_comp] at h1
    exact binomial_mono_ne_zero (w₁ hX.isQuotientCoveringMap) (w₁ hY.isQuotientCoveringMap)
      hX.mono_ne_zero hY.mono_ne_zero hbits.odd_choose h1
  obtain ⟨w, hw⟩ := Products.exists_zero_of_prod_charClass_ne_zero hp (fun _ => Finset.univ) hne
    G hG (fun w i j => by
      rw [ite_eq_left (Finset.mem_univ i), neg_one_mul]
      refine Fin.cases ?_ (fun i => ?_) i
      · change F (Function.update w 0 _ 0, Function.update w 0 _ 1) j = -F (w 0, w 1) j
        rw [Function.update_self, Function.update_of_ne (by decide)]
        exact congrArg (fun v : EuclideanSpace ℝ (Fin (p+q)) => v j) (hl (w 0) (w 1))
      · obtain rfl : i = 0 := Subsingleton.elim i 0
        change F (Function.update w 1 _ 0, Function.update w 1 _ 1) j = -F (w 0, w 1) j
        rw [Function.update_self, Function.update_of_ne (by decide)]
        exact congrArg (fun v : EuclideanSpace ℝ (Fin (p+q)) => v j) (hr (w 0) (w 1)))
  exact ⟨(w 0, w 1), by ext j; exact congrFun hw j⟩

end TopComb
