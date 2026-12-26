module

public import TopComb.IndexClasses.SectionCycles

@[expose] public section

/-!
# Euler classes and cycles

The Euler class `e(ξ)` of a normalized bundle is the restriction of the Thom class to the zero
section (`TopComb.IndexClasses.OrBundle.euler`). It is natural and multiplicative
(`TopComb.IndexClasses.OrBundle.euler_pull`, `TopComb.IndexClasses.OrBundle.euler_sum`).

Let `K` be the zero set of a cycle `c` given by a section `S` of `ξ`, and let `τ` be a section of a
second bundle `η` such that `(S, τ)` is transverse to zero and has one zero. Then `⟨e(η), c⟩` is `1`
or `-1` (`TopComb.IndexClasses.OrBundle.lam_euler`).
-/

noncomputable section

open Set Function Topology Module Bornology Filter
open TopComb.FramedManifolds TopComb.BaseBordism
open TopComb.InvolutionSignature (relCup_comm toAbs_res res_relCup_self)
open scoped ContDiff unitInterval

namespace TopComb.IndexClasses

namespace OrBundle

variable {K K' : Type} [TopologicalSpace K] [TopologicalSpace K']

/-- The zero section. -/
def zeroSec (ξ : OrBundle K) : C(K, ξ.T) :=
  ⟨fun x ↦ .of x 0 (map_zero _), Tot.continuous_iff.2 ⟨continuous_id, continuous_const⟩⟩

/-- **The Euler class.** -/
def euler (ξ : OrBundle K) : AbsH ℝ K ξ.rk := absPull ξ.zeroSec ξ.rk (toAbs ξ.T₀ ξ.rk ξ.Θ)

/-- **Naturality** of the Euler class. -/
theorem euler_pull (ξ : OrBundle K) (f : C(K', K)) : (ξ.pull f).euler = absPull f ξ.rk ξ.euler := by
  have h : toAbs (ξ.pull f).T₀ ξ.rk (ξ.pull f).Θ =
      absPull (ξ.pullTot f ξ.P) ξ.rk (toAbs ξ.T₀ ξ.rk ξ.Θ) := toAbs_pairPull _ _ _ _
  refine (congrArg (absPull (ξ.pull f).zeroSec ξ.rk) h).trans ?_
  exact (absPull_absPull _ _ _ _).trans (absPull_absPull f ξ.zeroSec ξ.rk _).symm

/-- The product of the classes of a pair, in the cohomology of the space. -/
theorem toAbs_relCup {X : Type} [TopologicalSpace X] {A B Z : Set X} {p q n : ℕ} (hA : IsOpen A)
    (hB : IsOpen B) (hZ : Z ⊆ A ∪ B) (h : p + q = n) (a : PairH ℝ X A p) (b : PairH ℝ X B q) :
    toAbs Z n (InvolutionSignature.relCup hA hB hZ h a b) =
      cohomologyCup h (toAbs A p a) (toAbs B q b) := by
  rw [← toAbs_res (empty_subset Z), res_relCup_self hA hB hZ h (empty_subset Z),
    InvolutionSignature.relCup_eq_cupPull hA hB _ (empty_subset B), toAbs_res, toAbs_cupPull,
    absPull_id]

/-- The projections of the total space of a sum. -/
def sumTot (ξ ξ' : OrBundle K) : C((ξ.sum ξ').T, ξ.T × ξ'.T) :=
  (splitTot ξ.P ξ'.P).comp ((ξ.prod ξ').pullTot ((ContinuousMap.id K).prodMk (.id K)) (ξ.prod ξ').P)

theorem mapsTo_sumTot (ξ ξ' : OrBundle K) :
    MapsTo (sumTot ξ ξ') (ξ.sum ξ').T₀ (splitCompl ξ.P ξ'.P) := fun _ hz ↦ mapsTo_splitTot hz

/-- The Thom class of a sum. -/
theorem sum_Θ (ξ ξ' : OrBundle K) : (ξ.sum ξ').Θ = pairPull (sumTot ξ ξ') (mapsTo_sumTot ξ ξ') _
    (cross (Z := splitCompl ξ.P ξ'.P) isOpen_vec_ne_zero isOpen_vec_ne_zero (fun _ hz ↦ hz) rfl
      ξ.Θ ξ'.Θ) := pairPull_pairPull _ _ _ _ _ _

/-- The pull back of the Thom class of a sum along a map given by its components. -/
theorem pairPull_sum_Θ {Y : Type} [TopologicalSpace Y] {D A B : Set Y} (ξ ξ' : OrBundle K)
    (φ : C(Y, (ξ.sum ξ').T)) (hφ : MapsTo φ D (ξ.sum ξ').T₀) (f : C(Y, ξ.T)) (f' : C(Y, ξ'.T))
    (hf : ∀ y, (sumTot ξ ξ' (φ y)).1 = f y) (hf' : ∀ y, (sumTot ξ ξ' (φ y)).2 = f' y)
    (hA : IsOpen A) (hB : IsOpen B) (hD : D ⊆ A ∪ B) (hfA : MapsTo f A ξ.T₀)
    (hfB : MapsTo f' B ξ'.T₀) : pairPull φ hφ _ (ξ.sum ξ').Θ =
      InvolutionSignature.relCup hA hB hD rfl (pairPull f hfA _ ξ.Θ) (pairPull f' hfB _ ξ'.Θ) := by
  rw [sum_Θ]
  refine (pairPull_pairPull _ _ _ _ _ _).trans ?_
  exact pairPull_cross_eq ((sumTot ξ ξ').comp φ) isOpen_vec_ne_zero isOpen_vec_ne_zero _ rfl hA hB
    hD _ f f' hf hf' hfA hfB _ _

/-- **The Euler class of a sum** is the product of the Euler classes. -/
theorem euler_sum (ξ ξ' : OrBundle K) :
    (ξ.sum ξ').euler = cohomologyCup rfl ξ.euler ξ'.euler := by
  have h := pairPull_sum_Θ (D := ∅) (A := ∅) (B := ∅) ξ ξ' (ξ.sum ξ').zeroSec (mapsTo_empty _ _)
    ξ.zeroSec ξ'.zeroSec (fun _ ↦ rfl) (fun _ ↦ rfl) isOpen_empty isOpen_empty (empty_subset _)
    (mapsTo_empty _ _) (mapsTo_empty _ _)
  have h₁ := (toAbs_pairPull _ _ _ _).symm.trans (congrArg (toAbs ∅ (ξ.rk + ξ'.rk)) h)
  refine h₁.trans ((toAbs_relCup isOpen_empty isOpen_empty _ rfl _ _).trans ?_)
  rw [toAbs_pairPull, toAbs_pairPull]
  rfl

/-- The inclusion of the total space of the first summand. -/
def inclTot (ξ ξ' : OrBundle K) : C(ξ.T, (ξ.sum ξ').T) :=
  ⟨fun z ↦ .of z.pt (z.vec, 0) (Prod.ext z.apply_vec
      (map_zero (ξ'.P z.pt))), Tot.continuous_iff.2
    ⟨Tot.continuous_pt, Tot.continuous_vec.prodMk continuous_const⟩⟩

theorem mapsTo_inclTot (ξ ξ' : OrBundle K) : MapsTo (inclTot ξ ξ') ξ.T₀ (ξ.sum ξ').T₀ :=
  fun z hz h ↦ hz (congrArg Prod.fst (show (z.vec, (0 : ξ'.E)) = 0 from h))

/-- The Thom class of a sum restricts to the product of the Thom class of the first summand and the
Euler class of the second. -/
theorem pairPull_inclTot [Nonempty K] (ξ ξ' : OrBundle K) :
    pairPull (inclTot ξ ξ') (mapsTo_inclTot ξ ξ') _ (ξ.sum ξ').Θ =
      ξ.thomMap (add_comm _ _) ξ'.euler := by
  have hA : IsOpen ξ.T₀ := isOpen_vec_ne_zero
  have hid : MapsTo (ContinuousMap.id ξ.T) ξ.T₀ ξ.T₀ := fun _ h ↦ h
  rw [pairPull_sum_Θ (A := ξ.T₀) (B := ∅) ξ ξ' (inclTot ξ ξ') (mapsTo_inclTot ξ ξ') (.id ξ.T)
    (ξ'.zeroSec.comp ξ.proj) (fun _ ↦ rfl) (fun _ ↦ Tot.ext rfl rfl) hA isOpen_empty
    subset_union_left hid (mapsTo_empty _ _), pairPull_id]
  have he : Even (ξ'.rk * ξ.rk) := (ξ.unit (Classical.arbitrary K)).even.mul_left _
  rw [relCup_comm isOpen_empty hA subset_union_right subset_union_left (add_comm _ _) rfl,
    he.neg_one_pow, one_smul, InvolutionSignature.relCup_eq_cupPull _ _ _ subset_rfl,
    toAbs_pairPull]
  refine (pairPull_id _ _ _).trans ?_
  rw [← absPull_absPull]
  exact (cupPull_comp (ContinuousMap.id ξ.T) ξ.proj _ _ _).symm

end OrBundle

/-! ### Cycles given by sections -/

section Sections

variable {X K E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {P : C(K, E →L[ℝ] E)} {O : Set X} {g : C(O, K)}
  {Q : X → E →L[ℝ] E} {S : X → E} {A : Set X}

/-- The class given by a cycle that is a positive multiple of a section. -/
theorem res_thomPull_of_section (H : IsTransverseZeroSet P O g Q S A) {c : C(X, ThomSpace P)}
    (hA : zeroSet c = A) (hO : finiteSet c ⊆ O) (t : C(finiteSet c, ℝ)) (ht : ∀ x, 0 < t x)
    (h₁ : ∀ x, (finiteMap c x).pt = g (inclusionMap hO x))
    (h₂ : ∀ x, (finiteMap c x).vec = t x • S x)
    {n : ℕ} (Φ : PairH ℝ (Tot P) {z | z.vec ≠ 0} n) :
    res O n (thomPull c Φ) = pairPull H.toTot (hA ▸ H.mapsTo_toTot) n Φ := by
  subst hA
  obtain ⟨U, hU⟩ := (bijective_res (k := ℝ) H.isClosed H.isOpen H.subset n).2
    (pairPull H.toTot H.mapsTo_toTot n Φ)
  have h := pairPull_thomPull_of_smul rfl hO H.toTot H.mapsTo_toTot t ht h₁ h₂ hU fun _ h ↦ h
  exact (congrArg (res O n) ((pairPull_id _ n _).symm.trans h)).trans hU

/-- The class of a section relative to a larger set than the zero set. -/
theorem res_widen_thomPull (H : IsTransverseZeroSet P O g Q S A) {c : C(X, ThomSpace P)}
    (hA : zeroSet c = A) (hO : finiteSet c ⊆ O) (t : C(finiteSet c, ℝ)) (ht : ∀ x, 0 < t x)
    (h₁ : ∀ x, (finiteMap c x).pt = g (inclusionMap hO x))
    (h₂ : ∀ x, (finiteMap c x).vec = t x • S x)
    {n : ℕ} (Φ : PairH ℝ (Tot P) {z | z.vec ≠ 0} n) {B : Set X} (hB : zeroSet c ⊆ B)
    (hm : MapsTo H.toTot {p : O | p.1 ∉ B} {z : Tot P | z.vec ≠ 0}) :
    res O n (widen hB n (thomPull c Φ)) = pairPull H.toTot hm n Φ := by
  have hid : MapsTo (ContinuousMap.id O) {p : O | p.1 ∉ B} {p : O | p.1 ∉ zeroSet c} :=
    fun p hp h ↦ hp (hB h)
  refine (res_pairPull_id (mapsTo_id_compl hB) hid (thomPull c Φ)).trans ?_
  rw [res_thomPull_of_section H hA hO t ht h₁ h₂ Φ]
  exact pairPull_pairPull _ _ _ _ _ _

end Sections

namespace OrBundle

variable {X K : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace K]
  {ξ η : OrBundle K} {O : Set X} {g : C(O, K)} {Q : X → ξ.E →L[ℝ] ξ.E} {S : X → ξ.E} {A : Set X}
  {Q₂ : X → ξ.E × η.E →L[ℝ] ξ.E × η.E} {τ : X → η.E}

/-- **The value of the Euler class**: if the section `(S, τ)` of the sum of `ξ` and `η` has one zero
and is transverse to zero there, the value of `e(η)` on the cycle of `S` is `1` or `-1`. -/
theorem lam_euler (H : IsTransverseZeroSet ξ.P O g Q S A) {c : C(X, ThomSpace ξ.P)}
    (hA : zeroSet c = A) (hO : finiteSet c ⊆ O) (hb : IsBounded (finiteSet c))
    (t : C(finiteSet c, ℝ)) (ht : ∀ x, 0 < t x)
    (h₁ : ∀ x, (finiteMap c x).pt = g (inclusionMap hO x))
    (h₂ : ∀ x, (finiteMap c x).vec = t x • S x) {z : X}
    (H₂ : IsTransverseZeroSet (ξ.sum η).P O g Q₂ (fun x ↦ (S x, τ x)) {z})
    {u : PairH ℝ X {0}ᶜ (ξ.rk + η.rk)} (hu : IsUnitClass u) :
    ξ.lam (add_comm _ _) u c η.euler = 1 ∨ ξ.lam (add_comm _ _) u c η.euler = -1 := by
  have := hu.finiteDimensional
  obtain ⟨c₂, hA₂, hO₂, t₂, hc₂, ht₂, h₁₂, h₂₂⟩ := exists_cycle_of_section H₂
  have hz : zeroSet c₂ ⊆ zeroSet c := by
    rw [hA, hA₂, singleton_subset_iff, H.mem_iff]
    have h := (H₂.mem_iff z).1 rfl
    exact ⟨h.1, congrArg Prod.fst h.2⟩
  have : Nonempty K := ⟨g ⟨z, ((H₂.mem_iff z).1 rfl).1⟩⟩
  suffices h : thomPull c (ξ.thomMap (add_comm _ _) η.euler) =
      widen hz (ξ.rk + η.rk) (thomPull c₂ (ξ.sum η).Θ) by
    rw [lam_apply, h, integ_widen hu.gen hz (hb.subset (zeroSet_subset c))]
    exact integ_eq_one_or_neg_one (ξ.sum η).idem (ξ.sum η).unit hu hc₂ hA₂
  subst hA
  refine (bijective_res (k := ℝ) (isClosed_zeroSet c) H.isOpen H.subset _).1 ?_
  rw [res_thomPull_of_section H rfl hO t ht h₁ h₂]
  have hS (p : O) (hp : p.1 ∉ zeroSet c) : S p ≠ 0 := fun h ↦ hp ((H.mem_iff p).2 ⟨p.2, h⟩)
  have hm : MapsTo H₂.toTot {p : O | p.1 ∉ zeroSet c} (ξ.sum η).T₀ := fun p hp h ↦
    hS p hp (congrArg Prod.fst (show (S p, τ p) = 0 from h))
  refine Eq.trans ?_ (res_widen_thomPull H₂ hA₂ hO₂ t₂ ht₂ h₁₂ h₂₂ (ξ.sum η).Θ hz hm).symm
  rw [← pairPull_inclTot]
  refine (pairPull_pairPull _ _ _ _ _ _).trans ?_
  let F : ((inclTot ξ η).comp H.toTot).Homotopy H₂.toTot :=
    { toFun := fun p ↦ .of (g p.2) (S p.2, (p.1 : ℝ) • τ p.2) (Prod.ext (H.apply_section p.2) (by
        have h := congrArg Prod.snd (H₂.apply_section p.2)
        refine ((η.P (g p.2)).map_smul _ _).trans (congrArg _ h)))
      continuous_toFun := by
        have h₅ : Continuous fun p : O ↦ (S p, τ p) := H₂.continuous_section
        exact Tot.continuous_iff.2 ⟨show Continuous fun p : I × O ↦ g p.2 by fun_prop,
          (h₅.fst.comp continuous_snd).prodMk
            (Continuous.smul (by fun_prop) (h₅.snd.comp continuous_snd))⟩
      map_zero_left := fun p ↦ Tot.ext rfl (Prod.ext rfl (zero_smul ℝ _))
      map_one_left := fun p ↦ Tot.ext rfl (Prod.ext rfl (one_smul ℝ _)) }
  refine DFunLike.congr_fun (pairPull_eq_of_homotopy _ _ F (fun s p hp h ↦ ?_) _) _
  exact hS p hp (congrArg Prod.fst (show (S p, (s : ℝ) • τ p) = 0 from h))

end OrBundle

end TopComb.IndexClasses
