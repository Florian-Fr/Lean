module

public import TopComb.Cohomology.DoubleCover.TransferSequence
public import TopComb.Cohomology.ModTwo.CohomologyRing
public import TopComb.Cohomology.ModTwo.CrossSquare

@[expose] public section

/-!
# The transfer of a double cover as a map of modules

Let `p : E → B` be a principal double cover with deck transformation `τ` and characteristic class
`w₁ ∈ H¹(B; 𝔽₂)`.

* `exists_w₁_cup_eq`: a class `x` of `B` with `p* x = 0` is a multiple of `w₁`. This is the
  exactness of the transfer sequence at the group preceding `Hⁿ(E)`.
* `transfer_cup_pull`: `tr (y ⌣ p* x) = tr y ⌣ x`, already for cochains.

For the total cohomology `H*(X; 𝔽₂) = Height.HRing X` let `transferRing : H*(E) → H*(B)` be the
linear map given by the transfer in every degree. Then

* `transferRing_mul_pullRing`: `tr (y · p* x) = tr y · x`; the transfer is linear over `H*(B)`, and
  its image is an ideal;
* `pullRing_transferRing`: `p* (tr y) = y + τ* y`, `transferRing_pullRing`: `tr (p* x) = 0`;
* `pullRing_eq_zero_iff`, `transferRing_eq_zero_iff`, `cls_w₁_mul_eq_zero_iff`: the sequence
  `H*(B) --w₁--> H*(B) --p*--> H*(E) --tr--> H*(B) --w₁--> H*(B)` is exact.
-/

noncomputable section

namespace TopComb.Height.DoubleCover

open CategoryTheory Topology TauCeti MonoidalCategory
open TopComb.Postnikov (pull)
open scoped Simplicial

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [MulAction ℤˣ E]
variable {p : C(E, B)} (hp : IsQuotientCoveringMap p ℤˣ)

/-! ### The kernel of the pullback -/

include hp in
/-- Pullback to the total space is injective in degree zero. -/
theorem pull_injective_zero {x : H B 0} (hx : pull p R 0 x = 0) : x = 0 := by
  obtain ⟨z, rfl⟩ := (Cx (Sing B)).moduleCat_homologyπ_surjective 0 x
  let z' : (Cx (Sing E)).cycles 0 := HomologicalComplex.cyclesMap (mapC (singMap p)) 0 z
  have h1 : (Cx (Sing E)).homologyπ 0 z' = 0 := (ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (mapC (singMap p)) 0) z).symm.trans hx
  have hz' : (Cx (Sing E)).iCycles 0 z' = (mapC (singMap p)).f 0 ((Cx (Sing B)).iCycles 0 z) :=
    HomologicalComplex.moduleCat_iCycles_cyclesMap_apply _ _ _ z
  obtain ⟨c, hc⟩ := ((Cx (Sing E)).moduleCat_homologyπ_eq_zero_iff (m := 0) (by simp) z').mp h1
  have h2 := congrArg ((Cx (Sing E)).iCycles 0) hc
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply, hz',
    (Cx (Sing E)).shape 0 0 (by simp)] at h2
  have h3 : (Cx (Sing B)).iCycles 0 z = 0 := by
    apply mapC_injective hp 0
    rw [map_zero]
    exact h2.symm
  have h4 : z = 0 := by
    apply HomologicalComplex.moduleCat_iCycles_injective
    rw [h3, map_zero]
  rw [h4, map_zero]

/-- **Exactness at the group preceding `Hⁿ(E)`**: a class of the base that vanishes on the total
space is a multiple of `w₁`. If the pullback of a cocycle `z` is the coboundary of `u`, then the
transfer `c` of `u` is a cocycle, and `w₁ ⌣ c = z`, by the cochain with the value
`u(s) + l(s₀) c(p s)` on the simplex below `s`, where `l(s₀)` is the label of the first vertex. -/
theorem exists_w₁_cup_eq {n m : ℕ} (h : 1 + n = m) {x : H B m} (hx : pull p R m x = 0) :
    ∃ y : H B n, cup h (w₁ hp) y = x := by
  obtain rfl : m = n + 1 := by omega
  let l := chosenLabel hp
  obtain ⟨z, rfl⟩ := (Cx (Sing B)).moduleCat_homologyπ_surjective (n + 1) x
  let z' : (Cx (Sing E)).cycles (n + 1) :=
    HomologicalComplex.cyclesMap (mapC (singMap p)) (n + 1) z
  have h1 : (Cx (Sing E)).homologyπ (n + 1) z' = 0 := (ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (mapC (singMap p)) (n + 1)) z).symm.trans hx
  obtain ⟨u, hu⟩ := ((Cx (Sing E)).moduleCat_homologyπ_eq_zero_iff (m := n) (by simp) z').mp h1
  have h2 : (Cx (Sing E)).d n (n + 1) u =
      (mapC (singMap p)).f (n + 1) ((Cx (Sing B)).iCycles (n + 1) z) := by
    have h3 := congrArg ((Cx (Sing E)).iCycles (n + 1)) hu
    rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply] at h3
    exact h3.trans (HomologicalComplex.moduleCat_iCycles_cyclesMap_apply _ _ _ z)
  -- the values of the primitive
  have hval (s : (Sing E) _⦋n + 1⦌) :
      ∑ i, valC _ n u ((Sing E).δ i s) = cycleValue z ((singMap p).app _ s) := by
    rw [← valC_d, h2, valC_mapC]
  let c : (Cx (Sing B)).X n := (transferCochain hp).f n u
  have hd : (Cx (Sing B)).d n (n + 1) c = 0 := by
    have h3 : (Cx (Sing B)).d n (n + 1) c =
        (transferCochain hp).f (n + 1) ((Cx (Sing E)).d n (n + 1) u) :=
      ConcreteCategory.congr_hom ((transferCochain hp).comm n (n + 1)) u
    rw [h3, h2]
    apply cochain_ext
    intro s
    obtain ⟨t, rfl⟩ := simplex_surj hp (n + 1) s
    refine (valC_transferCochain hp _ _ t).trans (Eq.trans ?_ (valC_zero _ _).symm)
    rw [valC_mapC, valC_mapC, project_deck, CharTwo.add_self_eq_zero]
  let c' : (Cx (Sing B)).cycles n := (Cx (Sing B)).moduleCatCyclesMk c (n + 1) (by simp) hd
  have hc' (s : (Sing B) _⦋n⦌) : cycleValue c' s = valC _ n c s :=
    congrArg (fun v ↦ valC (Sing B) n v s) (HomologicalComplex.iCycles_moduleCatCyclesMk ..)
  refine ⟨(Cx (Sing B)).homologyπ n c', ?_⟩
  refine ((TopCat.of B).singularCup_homologyπ F (λ_ R).inv (λ_ R).hom 1 n (n + 1) (by omega)
    (cocycle hp l) c').trans ?_
  rw [← sub_eq_zero, ← map_sub]
  -- the cochain on the base
  let a (s : (Sing E) _⦋n⦌) : F := l.value (vertexAt s 0) * valC _ n u s
  let v : (Cx (Sing E)).X n := (valC _ n).symm a
  have ha : valC _ n v = a := (valC _ n).apply_symm_apply a
  have hv (s : (Sing E) _⦋n⦌) : valC _ n ((transferCochain hp).f n v) ((singMap p).app _ s) =
      l.value (vertexAt s 0) * valC _ n c ((singMap p).app _ s) +
        valC _ n u ((singMap (deck hp (-1))).app _ s) := by
    rw [valC_transferCochain, valC_transferCochain, ha]
    simp only [a, vertexAt_singMap, deck_apply, l.flip]
    ring
  refine ((Cx (Sing B)).moduleCat_homologyπ_eq_zero_iff (m := n) (by simp) _).mpr
    ⟨(transferCochain hp).f n v, ?_⟩
  apply HomologicalComplex.moduleCat_iCycles_injective
  apply cochain_ext
  intro s
  obtain ⟨t, rfl⟩ := simplex_surj hp (n + 1) s
  rw [map_sub, sub_eq_add_neg, ← neg_one_smul F, show (-1 : F) = 1 by decide, one_smul, valC_add]
  refine Eq.trans ?_ (congrArg (· + _) (valC_cocycle_cup hp l c' t).symm)
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply, valC_d]
  have hface {k : ℕ} (f : C(E, E)) (s : (Sing E) _⦋k + 1⦌) (i : Fin (k + 2)) :
      (singMap f).app _ ((Sing E).δ i s) = (Sing E).δ i ((singMap f).app _ s) :=
    ConcreteCategory.congr_hom ((singMap f).naturality (SimplexCategory.δ i).op) s
  have hface' (s : (Sing E) _⦋n + 1⦌) (i : Fin (n + 2)) :
      (Sing B).δ i ((singMap p).app _ s) = (singMap p).app _ ((Sing E).δ i s) :=
    (ConcreteCategory.congr_hom ((singMap p).naturality (SimplexCategory.δ i).op) s).symm
  have h0 : ∑ i, valC _ n c ((singMap p).app _ ((Sing E).δ i t)) = 0 := by
    have h3 := valC_d n c ((singMap p).app _ t)
    rw [hd, valC_zero] at h3
    simpa only [hface'] using h3.symm
  simp only [hface', hv, Finset.sum_add_distrib, hface, hval, project_deck, hc']
  rw [Fin.sum_univ_succ] at h0 ⊢
  have hv0 : vertexAt ((Sing E).δ 0 t) 0 = vertexAt t 1 := vertexAt_face t (SimplexCategory.δ 0) 0
  have hvs (i : Fin (n + 1)) : vertexAt ((Sing E).δ i.succ t) 0 = vertexAt t 0 :=
    vertexAt_face t (SimplexCategory.δ i.succ) 0
  simp only [hv0, hvs, ← Finset.mul_sum]
  change _ = _ + cycleValue z ((singMap p).app _ t)
  generalize ∑ i : Fin (n + 1), valC _ n c ((singMap p).app _ ((Sing E).δ i.succ t)) = d at h0 ⊢
  generalize valC _ n c ((singMap p).app _ ((Sing E).δ 0 t)) = e at h0 ⊢
  generalize cycleValue z ((singMap p).app _ t) = g
  generalize l.value (vertexAt t 0) = l₀
  generalize l.value (vertexAt t 1) = l₁
  revert d e g l₀ l₁
  decide

/-- **Exactness**: a class of the base vanishes on the total space if and only if it is a multiple
of `w₁`. -/
theorem pull_eq_zero_iff_exists {n m : ℕ} (h : 1 + n = m) (x : H B m) :
    pull p R m x = 0 ↔ ∃ y : H B n, cup h (w₁ hp) y = x := by
  refine ⟨exists_w₁_cup_eq hp h, ?_⟩
  rintro ⟨y, rfl⟩
  have h0 : pull p R 1 (w₁ hp) = 0 := pull_class_zero hp _
  refine (TopCat.singularCup_naturality (TopCat.ofHom p) F (λ_ R).inv (λ_ R).hom 1 n m h
    (w₁ hp) y).symm.trans ?_
  exact (congrArg (fun a ↦ cup h a (pull p R n y)) h0).trans (by rw [map_zero]; rfl)

/-! ### Products with a transfer -/

/-- **The projection formula** `tr (y ⌣ p* x) = tr y ⌣ x`. -/
theorem transfer_cup_pull {i j n : ℕ} (h : i + j = n) (y : H E i) (x : H B j) :
    transfer hp n (cup h y (pull p R j x)) = cup h (transfer hp i y) x := by
  obtain ⟨z, rfl⟩ := (Cx (Sing E)).moduleCat_homologyπ_surjective i y
  obtain ⟨w, rfl⟩ := (Cx (Sing B)).moduleCat_homologyπ_surjective j x
  let z' := HomologicalComplex.cyclesMap (transferCochain hp) i z
  let w' := HomologicalComplex.cyclesMap (mapC (singMap p)) j w
  have h1 : transfer hp i ((Cx (Sing E)).homologyπ i z) = (Cx (Sing B)).homologyπ i z' :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (transferCochain hp) i) z
  have h2 : pull p R j ((Cx (Sing B)).homologyπ j w) = (Cx (Sing E)).homologyπ j w' :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (mapC (singMap p)) j) w
  rw [h1, h2]
  let q := TauCeti.ChainComplex.cupCycles F ((TopCat.of E).alexanderWhitneyDiagonal (λ_ R).inv)
    (λ_ R).hom i j n h z w'
  have h3 : cup h ((Cx (Sing E)).homologyπ i z) ((Cx (Sing E)).homologyπ j w') =
      (Cx (Sing E)).homologyπ n q :=
    (TopCat.of E).singularCup_homologyπ F (λ_ R).inv (λ_ R).hom i j n h z w'
  rw [h3]
  refine (ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (transferCochain hp) n) q).trans ?_
  refine Eq.trans ?_ ((TopCat.of B).singularCup_homologyπ F (λ_ R).inv (λ_ R).hom i j n h z' w).symm
  refine congrArg ((Cx (Sing B)).homologyπ n) ?_
  apply HomologicalComplex.moduleCat_iCycles_injective
  apply cochain_ext
  intro s
  obtain ⟨t, rfl⟩ := simplex_surj hp n s
  let front := SimplexCategory.subinterval (n := n) 0 i (by omega)
  let back := SimplexCategory.subinterval (n := n) i j (by omega)
  have hm {k : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) (t : (Sing E) _⦋n⦌) : (Sing B).map θ.op ((singMap p).app _ t) =
      (singMap p).app _ ((Sing E).map θ.op t) :=
    (ConcreteCategory.congr_hom ((singMap p).naturality θ.op) t).symm
  have hm' {k : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) (t : (Sing E) _⦋n⦌) :
      (Sing E).map θ.op ((singMap (deck hp (-1))).app _ t) =
        (singMap (deck hp (-1))).app _ ((Sing E).map θ.op t) :=
    (ConcreteCategory.congr_hom ((singMap (deck hp (-1))).naturality θ.op) t).symm
  have hq (t : (Sing E) _⦋n⦌) : valC _ n ((Cx (Sing E)).iCycles n q) t =
      cycleValue z ((Sing E).map front.op t) *
        cycleValue w ((singMap p).app _ ((Sing E).map back.op t)) := by
    refine (congrArg (fun v ↦ valC (Sing E) n v t)
      (TauCeti.ChainComplex.iCycles_cupCycles _ _ i j n h z w')).trans ?_
    refine (TopCat.cochainValuesEquiv_cupCochain_alexanderWhitneyDiagonal (TopCat.of E) F
      i j n h ((Cx (Sing E)).iCycles i z) ((Cx (Sing E)).iCycles j w') t).trans ?_
    refine congrArg₂ (· * ·) rfl ?_
    refine Eq.trans ?_ (valC_mapC p j ((Cx (Sing B)).iCycles j w) _)
    exact congrArg (fun v ↦ valC (Sing E) j v ((Sing E).map back.op t))
      (HomologicalComplex.moduleCat_iCycles_cyclesMap_apply _ j (mapC (singMap p)) w)
  refine (congrArg (fun v ↦ valC (Sing B) n v ((singMap p).app _ t))
    (HomologicalComplex.moduleCat_iCycles_cyclesMap_apply _ n (transferCochain hp) q)).trans ?_
  refine (valC_transferCochain hp n _ t).trans ?_
  rw [hq, hq, hm', hm', project_deck, ← add_mul]
  refine Eq.trans ?_ (congrArg (fun v ↦ valC (Sing B) n v ((singMap p).app _ t))
    (TauCeti.ChainComplex.iCycles_cupCycles _ _ i j n h z' w)).symm
  refine Eq.trans ?_ (TopCat.cochainValuesEquiv_cupCochain_alexanderWhitneyDiagonal (TopCat.of B) F
    i j n h ((Cx (Sing B)).iCycles i z') ((Cx (Sing B)).iCycles j w) ((singMap p).app _ t)).symm
  refine congrArg₂ (· * ·) ?_ (congrArg (cycleValue w) (hm back t).symm)
  refine Eq.trans ?_ (congrArg (cycleValue z') (hm front t).symm)
  refine Eq.trans ?_ (congrArg (fun v ↦ valC (Sing B) i v
    ((singMap p).app _ ((Sing E).map front.op t)))
      (HomologicalComplex.moduleCat_iCycles_cyclesMap_apply _ i (transferCochain hp) z)).symm
  exact (valC_transferCochain hp i _ _).symm

/-! ### Total cohomology -/

/-- **The transfer** `H*(E; 𝔽₂) → H*(B; 𝔽₂)` in all degrees. -/
def transferRing : HRing E →ₗ[F] HRing B := DirectSum.lmap fun n ↦ (transfer hp n).hom

@[simp] theorem transferRing_cls (n : ℕ) (y : H E n) :
    transferRing hp (cls n y) = cls n (transfer hp n y) := DirectSum.lmap_lof _ _ _

@[simp] theorem transferRing_apply (y : HRing E) (n : ℕ) :
    transferRing hp y n = transfer hp n (y n) := DirectSum.lmap_apply _ _ _

/-- Two linear maps on `H*(X; 𝔽₂)` that agree on homogeneous classes are equal. -/
theorem hRing_induction {X : Type} [TopologicalSpace X] {P : HRing X → Prop} (zero : P 0)
    (cls : ∀ n a, P (cls n a)) (add : ∀ y z, P y → P z → P (y + z)) (z : HRing X) : P z :=
  DirectSum.induction_on z zero cls add

/-- **The projection formula** `tr (y · p* x) = tr y · x`. -/
theorem transferRing_mul_pullRing (y : HRing E) (x : HRing B) :
    transferRing hp (y * pullRing p x) = transferRing hp y * x := by
  induction x using hRing_induction with
  | zero => rw [map_zero, mul_zero, mul_zero, map_zero]
  | add x x' hx hx' => rw [map_add, mul_add, mul_add, map_add, hx, hx']
  | cls j x =>
    induction y using hRing_induction with
    | zero => rw [map_zero, zero_mul, zero_mul, map_zero]
    | add y y' hy hy' => rw [map_add, add_mul, add_mul, map_add, hy, hy']
    | cls i y =>
      rw [pullRing_cls, cls_mul rfl, transferRing_cls, transferRing_cls, cls_mul rfl,
        transfer_cup_pull]

/-- The projection formula with the pulled-back factor on the left. -/
theorem transferRing_pullRing_mul (x : HRing B) (y : HRing E) :
    transferRing hp (pullRing p x * y) = x * transferRing hp y := by
  rw [mul_comm, transferRing_mul_pullRing, mul_comm]

/-- The transfer of a class pulled back from the base is zero. -/
@[simp] theorem transferRing_pullRing (x : HRing B) : transferRing hp (pullRing p x) = 0 :=
  DFinsupp.ext fun n ↦ by
    change transferRing hp (pullRing p x) n = 0
    rw [transferRing_apply, pullRing_apply]
    exact transfer_pull hp n (x n)

/-- `p* (tr y) = y + τ* y`, with the deck transformation `τ`. -/
theorem pullRing_transferRing (y : HRing E) :
    pullRing p (transferRing hp y) = y + pullRing (deck hp (-1)) y :=
  DFinsupp.ext fun n ↦ by
    change pullRing p (transferRing hp y) n = (y + pullRing (deck hp (-1)) y) n
    rw [pullRing_apply, transferRing_apply, DirectSum.add_apply, pullRing_apply, pull_transfer]

/-- The transfer is invariant under the deck transformation. -/
theorem transferRing_deck (y : HRing E) :
    transferRing hp (pullRing (deck hp (-1)) y) = transferRing hp y := by
  have h := transferRing_pullRing hp (transferRing hp y)
  rw [pullRing_transferRing, map_add, add_eq_zero_iff_neg_eq, hRing_neg] at h
  exact h.symm

/-- **Exactness at `H*(E)`**: `tr y = 0` if and only if `y` is pulled back from the base. -/
theorem transferRing_eq_zero_iff (y : HRing E) :
    transferRing hp y = 0 ↔ ∃ x, pullRing p x = y := by
  constructor
  · intro h
    have h1 (n : ℕ) : ∃ x, pull p R n x = y n := exists_pull_eq hp n _ (by
      rw [← transferRing_apply, h]
      rfl)
    classical
    choose x hx using h1
    refine ⟨∑ n ∈ DFinsupp.support y, cls n (x n), ?_⟩
    rw [map_sum]
    refine Eq.trans ?_ (DirectSum.sum_support_of y)
    exact Finset.sum_congr rfl fun n _ ↦ by rw [pullRing_cls, hx]; rfl
  · rintro ⟨x, rfl⟩
    exact transferRing_pullRing hp x

/-- **Exactness at `H*(B)`**: `w₁ x = 0` if and only if `x` is a transfer. -/
theorem cls_w₁_mul_eq_zero_iff (x : HRing B) :
    cls 1 (w₁ hp) * x = 0 ↔ ∃ y, transferRing hp y = x := by
  constructor
  · intro h
    have h1 (n : ℕ) : cup (add_comm 1 n) (w₁ hp) (x n) = 0 := by
      rw [cup_comm _ rfl]
      have := congrArg (fun z : HRing B ↦ z (n + 1)) ((mul_comm _ _).trans h)
      rw [mul_cls_apply, dite_eq_left (by omega)] at this
      exact this
    have h2 (n : ℕ) : ∃ y, transfer hp n y = x n := (w₁_cup_eq_zero_iff hp _ _).mp (h1 n)
    classical
    choose y hy using h2
    refine ⟨∑ n ∈ DFinsupp.support x, cls n (y n), ?_⟩
    rw [map_sum]
    refine Eq.trans ?_ (DirectSum.sum_support_of x)
    exact Finset.sum_congr rfl fun n _ ↦ by rw [transferRing_cls, hy]; rfl
  · rintro ⟨y, rfl⟩
    rw [← transferRing_pullRing_mul, pullRing_cls,
      show pull p R 1 (w₁ hp) = 0 from pull_class_zero hp _, map_zero, zero_mul, map_zero]

/-- **Exactness at the preceding `H*(B)`**: `p* x = 0` if and only if `x` is a multiple of `w₁`. -/
theorem pullRing_eq_zero_iff (x : HRing B) :
    pullRing p x = 0 ↔ ∃ y, cls 1 (w₁ hp) * y = x := by
  constructor
  · intro h
    have h1 (n : ℕ) : pull p R n (x n) = 0 := by
      rw [← pullRing_apply, h]
      rfl
    have h2 (n : ℕ) : ∃ y : HRing B, cls 1 (w₁ hp) * y = cls n (x n) := by
      cases n with
      | zero => exact ⟨0, by rw [pull_injective_zero hp (h1 0), map_zero, mul_zero]⟩
      | succ n =>
        obtain ⟨y, hy⟩ := exists_w₁_cup_eq hp (add_comm 1 n) (h1 (n + 1))
        exact ⟨cls n y, by rw [cls_mul (add_comm 1 n), hy]⟩
    classical
    choose y hy using h2
    refine ⟨∑ n ∈ DFinsupp.support x, y n, ?_⟩
    rw [Finset.mul_sum]
    refine Eq.trans ?_ (DirectSum.sum_support_of x)
    exact Finset.sum_congr rfl fun n _ ↦ hy n
  · rintro ⟨y, rfl⟩
    rw [map_mul, pullRing_cls, show pull p R 1 (w₁ hp) = 0 from pull_class_zero hp _, map_zero,
      zero_mul]

variable {E' B' : Type} [TopologicalSpace E'] [TopologicalSpace B'] [MulAction ℤˣ E']
variable {p' : C(E', B')} (hq : IsQuotientCoveringMap p' ℤˣ)

/-- **Naturality of the transfer** for an equivariant map `f : E → E'` of double covers over
`g : B → B'`. -/
theorem transferRing_natural (f : C(E, E')) (g : C(B, B')) (h : ∀ e, p' (f e) = g (p e))
    (he : ∀ e, f ((-1 : ℤˣ) • e) = (-1 : ℤˣ) • f e) (y : HRing E') :
    transferRing hp (pullRing f y) = pullRing g (transferRing hq y) :=
  DFinsupp.ext fun n ↦ by
    change transferRing hp (pullRing f y) n = pullRing g (transferRing hq y) n
    rw [transferRing_apply, pullRing_apply, pullRing_apply, transferRing_apply]
    exact transfer_natural hp hq f g h he n (y n)

end TopComb.Height.DoubleCover
