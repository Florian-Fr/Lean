module

public import TopologicalFLM.SteenrodCochains
public import TopologicalFLM.CupOneEvaluation
import all TopologicalFLM.CupOneCochains

/-!
# Steenrod squares on mod-two singular cohomology

A singular cochain is the function of its values on singular simplices (`vals`), so the
cup-`i` products of `SteenrodCochains` act on singular cochains (`cupI`). They satisfy
Steenrod's coboundary formula (`d_cupI`) and are natural (`cupI_natural`).

For a class `x ∈ H^q(X; F₂)` represented by a cocycle `a`, the Steenrod square
`sq i x ∈ H^{q+i}(X; F₂)` is the class of `a ∪_{q-i} a`, evaluated in degree `q + i`.
This is Steenrod's definition. It does not depend on the representative (`sq_classOf`)
or on the system of higher diagonals (`sq_eq_cupIWith`), and it is natural
(`sq_natural`). Moreover `Sq^q x = x ⌣ x` (`sq_self`) and `Sq^i = 0` on `H^q` for
`i > q` (`sq_eq_zero_of_lt`).

`sqs [i₁, …, i_t]` is the composite `Sq^{i₁} ⋯ Sq^{i_t}`. Applied to Corollary 24 it
gives the example that follows it in the paper (`Postnikov.steenrod_bound`).
-/
@[expose] public section
noncomputable section

namespace TopologicalFLM.Geometry.CupOne

open CategoryTheory HomologicalComplex Postnikov Simplicial
attribute [local instance 1500] ModuleCat.instLinear

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The singular simplicial set of `X`. -/
abbrev sing (X : Type) [TopologicalSpace X] : SSet := TopCat.toSSet.obj (.of X)

/-- The map of singular simplicial sets induced by a map of spaces. -/
abbrev singMap (f : C(X,Y)) : sing X ⟶ sing Y := TopCat.toSSet.map (TopCat.ofHom f)

/-- A singular cochain is the function of its values on singular simplices. -/
def vals {n : ℕ} : Co X n ≃ₗ[ℤ] (sing X _⦋n⦌ → F) := TauCeti.cochainValuesEquiv ℤ M (sing X) n

theorem vals_d {n : ℕ} (x : Co X n) : vals (d x) = Steenrod.cobd1 (vals x) := by
  funext σ
  exact (TauCeti.cochainValuesEquiv_d ℤ M (sing X) n x σ).trans
    (by simp [Steenrod.cobd1, vals])

theorem vals_restrict (f : C(X,Y)) {n : ℕ} (x : Co Y n) :
    vals (restrict f x) = fun σ => vals x ((singMap f).app _ σ) := by
  funext σ
  exact TauCeti.cochainValuesEquiv_chainComplexMap ℤ M (sing X) (singMap f) n x σ

/-- A cochain of degree `p`, as a cochain in every degree. -/
def fam {p : ℕ} (x : Co X p) : Steenrod.Cochains (sing X) := Pi.single p (vals x)

theorem fam_self {p : ℕ} (x : Co X p) : fam x p = vals x := Pi.single_eq_same _ _

theorem fam_ne {p m : ℕ} (x : Co X p) (h : m ≠ p) : fam x m = 0 := Pi.single_eq_of_ne h _

theorem fam_add {p : ℕ} (x y : Co X p) : fam (x + y) = fam x + fam y := by
  simp [fam, Pi.single_add]

theorem fam_zero (p : ℕ) : fam (0 : Co X p) = 0 := by
  simp [fam]

theorem fam_d {n : ℕ} (x : Co X n) : fam (d x) = Steenrod.cobd (fam x) := by
  funext m
  rcases m with _ | m
  · rw [fam_ne _ (by omega)]
    rfl
  · by_cases h : m = n
    · subst h
      rw [fam_self, Steenrod.cobd_succ_apply, fam_self, vals_d]
    · rw [fam_ne _ (by omega), Steenrod.cobd_succ_apply, fam_ne _ h]
      funext τ
      simp [Steenrod.cobd1]

theorem fam_restrict (f : C(X,Y)) {n : ℕ} (x : Co Y n) :
    fam (restrict f x) = Steenrod.pullC (singMap f) (fam x) := by
  funext m σ
  by_cases h : m = n
  · subst h
    simp [Steenrod.pullC, fam_self, vals_restrict]
  · simp [Steenrod.pullC, fam_ne _ h]

/-! ### Cup-`i` products of singular cochains -/

/-- The cup-`i` product of singular cochains, evaluated in degree `n`. -/
def cupI (i n : ℕ) {p q : ℕ} (a : Co X p) (b : Co X q) : Co X n :=
  vals.symm (Steenrod.cup i (fam a) (fam b) n)

theorem vals_cupI (i n : ℕ) {p q : ℕ} (a : Co X p) (b : Co X q) :
    vals (cupI i n a b) = Steenrod.cup i (fam a) (fam b) n :=
  LinearEquiv.apply_symm_apply _ _

/-- The correction term `a ∪ᵢ₋₁ b + b ∪ᵢ₋₁ a` of the coboundary formula, zero for `i = 0`. -/
def symCupI (i n : ℕ) {p q : ℕ} (a : Co X p) (b : Co X q) : Co X n :=
  match i with
  | 0 => 0
  | k + 1 => cupI k n a b + cupI k n b a

theorem vals_symCupI (i n : ℕ) {p q : ℕ} (a : Co X p) (b : Co X q) :
    vals (symCupI i n a b) = Steenrod.symCup i (fam a) (fam b) n := by
  cases i with
  | zero => simp [symCupI, Steenrod.symCupWith]
  | succ k => simp [symCupI, Steenrod.symCupWith, vals_cupI]

/-- **Steenrod's coboundary formula** for singular cochains. -/
theorem d_cupI (i n : ℕ) {p q : ℕ} (a : Co X p) (b : Co X q) :
    d (cupI i n a b) =
      cupI i (n + 1) (d a) b + cupI i (n + 1) a (d b) + symCupI i (n + 1) a b := by
  apply vals.injective
  rw [vals_d, vals_cupI, map_add, map_add, vals_cupI, vals_cupI, vals_symCupI, fam_d, fam_d]
  have e := congrFun (Steenrod.cobd_cup i (fam a) (fam b)) (n + 1)
  simpa using e

/-- Cup-`i` products are natural. -/
theorem cupI_natural (f : C(X,Y)) (i n : ℕ) {p q : ℕ} (a : Co Y p) (b : Co Y q) :
    restrict f (cupI i n a b) = cupI i n (restrict f a) (restrict f b) := by
  apply vals.injective
  rw [vals_restrict, vals_cupI, vals_cupI, fam_restrict, fam_restrict, Steenrod.cup_pull]
  rfl

/-! ### Squares -/

/-- The cochain `a ∪_{q-i} a` of degree `q + i`, for a cochain `a` of degree `q`. -/
def sqCochain (i : ℕ) {q : ℕ} (a : Co X q) : Co X (q + i) := cupI (q - i) (q + i) a a

theorem sqCochain_eq (i : ℕ) {q : ℕ} (a : Co X q) : sqCochain i a = cupI (q - i) (q + i) a a :=
  rfl

theorem vals_sqCochain (i : ℕ) {q : ℕ} (a : Co X q) :
    vals (sqCochain i a) = Steenrod.cup (q - i) (fam a) (fam a) (q + i) :=
  vals_cupI _ _ _ _

theorem sqCochain_natural (f : C(X,Y)) (i : ℕ) {q : ℕ} (a : Co Y q) :
    restrict f (sqCochain i a) = sqCochain i (restrict f a) :=
  cupI_natural f _ _ a a

theorem cobd_fam_of_closed {q : ℕ} (a : Co X q) (ha : d a = 0) : Steenrod.cobd (fam a) = 0 := by
  rw [← fam_d, ha, fam_zero]

theorem closed_sq (i : ℕ) {q : ℕ} (a : Co X q) (ha : d a = 0) : d (sqCochain i a) = 0 := by
  apply vals.injective
  rw [vals_d, map_zero, vals_sqCochain]
  have e := congrFun (Steenrod.cobd_cup_self (q - i) (fam a) (cobd_fam_of_closed a ha))
    (q + i + 1)
  simpa using e

theorem classOf_congr {n : ℕ} {z z' : Co X n} (h : z = z') (hz : d z = 0) :
    classOf z hz = classOf z' (h ▸ hz) := by
  subst h; rfl

theorem classOf_eq_of_eq {n : ℕ} {z z' : Co X n} (h : z = z') (hz : d z = 0) (hz' : d z' = 0) :
    classOf z hz = classOf z' hz' := by
  subst h; rfl

/-- A cocycle whose values are a coboundary of cochains on the singular set is
cohomologous to zero. -/
theorem classOf_eq_zero_of {m n : ℕ} (h : m + 1 = n) (w : Co X n) (hw : d w = 0)
    (c : Steenrod.Cochains (sing X)) (e : vals w = Steenrod.cobd c n) : classOf w hw = 0 := by
  subst h
  rw [classOf_eq_zero_iff]
  refine ⟨vals.symm (c m), vals.injective ?_⟩
  rw [vals_d, LinearEquiv.apply_symm_apply, e, Steenrod.cobd_succ_apply]

/-- Changing a cocycle by a coboundary does not change the class of its square. -/
theorem sq_change (i : ℕ) {p : ℕ} (b : Co X (p + 1)) (hb : d b = 0) (v : Co X p)
    (hbv : d (b + d v) = 0) :
    classOf (sqCochain i (b + d v)) (closed_sq i _ hbv) =
      classOf (sqCochain i b) (closed_sq i b hb) := by
  set j := p + 1 - i
  let W := Steenrod.cup (j + 1) (fam b) (Steenrod.cobd (fam v)) +
    Steenrod.cup j (fam v) (Steenrod.cobd (fam v)) + Steenrod.prevCup j (fam v)
  have e : vals (sqCochain i (b + d v)) = vals (sqCochain i b) + Steenrod.cobd W (p + 1 + i) := by
    rw [vals_sqCochain, vals_sqCochain, fam_add, fam_d,
      Steenrod.cup_change _ _ _ (cobd_fam_of_closed b hb)]
    rfl
  let w : Co X (p + 1 + i) := vals.symm (Steenrod.cobd W (p + 1 + i))
  have hw' : sqCochain i (b + d v) = sqCochain i b + w :=
    vals.injective (by rw [map_add, e]; simp [w])
  have hw : d w = 0 := by
    have h1 := closed_sq i _ hbv
    rw [hw', show d (sqCochain i b + w) = d (sqCochain i b) + d w from
      Preadditive.comp_add .., closed_sq i b hb, zero_add] at h1
    exact h1
  have hz : classOf w hw = 0 :=
    classOf_eq_zero_of (show p + i + 1 = p + 1 + i by omega) w hw W (by simp [w])
  rw [classOf_congr hw', classOf_add _ _ (closed_sq i b hb) hw, hz, add_zero]

def sqOnCycles (i : ℕ) {q : ℕ} (a : (cochains X).cycles q) : Class X F (q + i) :=
  classOf (sqCochain i (val a)) (closed_sq i _ (d_val a))

/-- The defining equation of `sqOnCycles`. Proofs rewrite with it instead of unfolding
`sqOnCycles`, which keeps kernel replay cheap. -/
theorem sqOnCycles_eq_classOf (i : ℕ) {q : ℕ} (a : (cochains X).cycles q) :
    sqOnCycles i a = classOf (sqCochain i (val a)) (closed_sq i _ (d_val a)) := rfl

theorem sqOnCycles_congr (i : ℕ) {q : ℕ} {a b : (cochains X).cycles q}
    (h : (cochains X).iCycles q a = (cochains X).iCycles q b) :
    sqOnCycles i a = sqOnCycles i b := by
  rw [sqOnCycles_eq_classOf, sqOnCycles_eq_classOf]
  exact classOf_eq_of_eq (congrArg (sqCochain i) (show val a = val b from h)) _ _

/-- Cohomologous cycles are equal when the incoming differential vanishes. -/
theorem iCycles_eq_of_d_eq_zero {K : CochainComplex (ModuleCat.{0} ℤ) ℕ} {q m : ℕ}
    (hm : (ComplexShape.up ℕ).prev q = m) (h0 : K.d m q = 0) (a b : K.cycles q)
    (e : K.homologyπ q a = K.homologyπ q b) : K.iCycles q a = K.iCycles q b := by
  obtain ⟨v, hv⟩ := (K.moduleCat_homologyπ_eq_iff hm a b).mp e
  rw [h0] at hv
  exact sub_eq_zero.mp (hv.symm.trans (by simp))

theorem exists_d_eq_sub {p : ℕ} (a b : (cochains X).cycles (p + 1))
    (e : (cochains X).homologyπ _ a = (cochains X).homologyπ _ b) :
    ∃ v : Co X p, d v = val a - val b := by
  obtain ⟨v, hv⟩ :=
    ((cochains X).moduleCat_homologyπ_eq_iff (CochainComplex.prev_nat_succ p) a b).mp e
  exact ⟨v, hv⟩

theorem add_d_eq {p : ℕ} (a b : (cochains X).cycles (p + 1)) (v : Co X p)
    (hv : d v = val a - val b) : val b + d v = val a := by
  rw [hv]; abel

/-- `sq_change` for two cocycles that differ by a coboundary. -/
theorem sq_change' (i : ℕ) {p : ℕ} (z w : Co X (p + 1)) (hz : d z = 0) (hw : d w = 0)
    (v : Co X p) (h : z = w + d v) :
    classOf (sqCochain i z) (closed_sq i z hz) = classOf (sqCochain i w) (closed_sq i w hw) := by
  subst h
  exact sq_change i w hw v hz

theorem sqOnCycles_eq_of_d (i : ℕ) {p : ℕ} (a b : (cochains X).cycles (p + 1)) (v : Co X p)
    (hv : d v = val a - val b) : sqOnCycles i a = sqOnCycles i b := by
  rw [sqOnCycles_eq_classOf, sqOnCycles_eq_classOf]
  exact sq_change' i (val a) (val b) (d_val a) (d_val b) v (add_d_eq a b v hv).symm

theorem sqOnCycles_eq_succ (i : ℕ) {p : ℕ} (a b : (cochains X).cycles (p + 1))
    (e : (cochains X).homologyπ _ a = (cochains X).homologyπ _ b) :
    sqOnCycles i a = sqOnCycles i b := by
  obtain ⟨v, hv⟩ := exists_d_eq_sub a b e
  exact sqOnCycles_eq_of_d i a b v hv

theorem sqOnCycles_eq (i : ℕ) {q : ℕ} (a b : (cochains X).cycles q)
    (e : (cochains X).homologyπ _ a = (cochains X).homologyπ _ b) :
    sqOnCycles i a = sqOnCycles i b := by
  cases q with
  | zero =>
    exact sqOnCycles_congr i (iCycles_eq_of_d_eq_zero CochainComplex.prev_nat_zero
      ((cochains X).shape _ _ (by simp)) a b e)
  | succ p => exact sqOnCycles_eq_succ i a b e

/-- **The Steenrod square** `Sq i : H^q(X; F₂) → H^{q+i}(X; F₂)`: the class of
`a ∪_{q-i} a` for a cocycle `a` representing the class. -/
def sq (i : ℕ) {q : ℕ} (x : Class X F q) : Class X F (q + i) :=
  sqOnCycles i (((cochains X).moduleCat_homologyπ_surjective _ x).choose)

theorem sq_classOf (i : ℕ) {q : ℕ} (a : Co X q) (ha : d a = 0) :
    sq i (classOf a ha) = classOf (sqCochain i a) (closed_sq i a ha) := by
  let z := (cochains X).moduleCatCyclesMk a (q + 1) (by simp) ha
  have vz : val z = a := iCycles_moduleCatCyclesMk ..
  have hz : (cochains X).homologyπ _ z = classOf a ha := by
    rw [← classOf_val z]
    exact classOf_congr vz _
  have h := sqOnCycles_eq i _ z
    ((((cochains X).moduleCat_homologyπ_surjective _ (classOf a ha)).choose_spec).trans hz.symm)
  refine h.trans ?_
  rw [sqOnCycles_eq_classOf]
  exact classOf_eq_of_eq (congrArg (sqCochain i) vz) _ _

/-- Steenrod squares are natural. -/
theorem sq_natural (f : C(X,Y)) (i : ℕ) {q : ℕ} (x : Class Y F q) :
    pull f M (q + i) (sq i x) = sq i (pull f M q x) := by
  obtain ⟨a, rfl⟩ := (cochains Y).moduleCat_homologyπ_surjective _ x
  rw [← classOf_val a, sq_classOf, pull_classOf, pull_classOf, sq_classOf]
  exact classOf_congr (sqCochain_natural f i (val a)) _

/-! ### The top square and the vanishing range -/

theorem vals_cupI_zero {p q : ℕ} (a : Co X p) (b : Co X q) (σ : sing X _⦋p + q⦌) :
    vals (cupI 0 (p + q) a b) σ =
      vals a ((sing X).map (SimplexCategory.subinterval 0 p (by omega)).op σ) *
        vals b ((sing X).map (SimplexCategory.subinterval p q (by omega)).op σ) := by
  rw [vals_cupI, Steenrod.cup_zero_apply, Finset.sum_eq_single (p, q)]
  · simp only [fam_self, Steenrod.front_eq_subinterval (show 0 + p ≤ p + q by omega),
      Steenrod.back_eq_subinterval (show p + q ≤ p + q by omega) rfl]
  · rintro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    by_cases h : x.1 = p
    · rw [fam_ne b (fun h2 => hne (Prod.ext h h2))]
      simp
    · rw [fam_ne a h]
      simp
  · intro h
    simp at h

theorem cupI_zero_eq_zero {p q n : ℕ} (h : p + q ≠ n) (a : Co X p) (b : Co X q) :
    cupI 0 n a b = 0 := by
  apply vals.injective
  funext σ
  rw [vals_cupI, Steenrod.cup_zero_apply, map_zero]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  by_cases h1 : x.1 = p
  · rw [fam_ne b (show x.2 ≠ q by omega)]
    simp
  · rw [fam_ne a h1]
    simp

theorem vals_product {p q : ℕ} (a : Co X p) (b : Co X q) (σ : sing X _⦋p + q⦌) :
    vals (product (p + q) a b) σ =
      vals a ((sing X).map (SimplexCategory.subinterval 0 p (by omega)).op σ) *
        vals b ((sing X).map (SimplexCategory.subinterval p q (by omega)).op σ) := by
  simp only [vals, TauCeti.cochainValuesEquiv_apply]
  unfold product
  rw [← ModuleCat.comp_apply,
    TopCat.ιChainComplex_alexanderWhitneyDiagonal_f_tensorCochain (TopCat.of X) _ _ p q _ rfl]
  rfl

/-- The cup-zero product of singular cochains is the Alexander–Whitney product. -/
theorem cupI_zero_eq_product {p q : ℕ} (a : Co X p) (b : Co X q) :
    cupI 0 (p + q) a b = product (p + q) a b :=
  vals.injective (funext fun σ => (vals_cupI_zero a b σ).trans (vals_product a b σ).symm)

/-- `Sq^q` is the cup square on `H^q`. -/
theorem sq_self {q : ℕ} (x : Class X F q) : sq q x = cup (multiplication F) rfl x x := by
  obtain ⟨a, rfl⟩ := (cochains X).moduleCat_homologyπ_surjective _ x
  rw [← classOf_val a, sq_classOf]
  have e : sqCochain q (val a) = product (q + q) (val a) (val a) := by
    rw [sqCochain_eq]
    rw [Nat.sub_self]
    exact cupI_zero_eq_product _ _
  rw [classOf_congr e, classOf_product rfl]

/-- `Sq^i` vanishes on `H^q` for `i > q`. -/
theorem sq_eq_zero_of_lt {q i : ℕ} (h : q < i) (x : Class X F q) : sq i x = 0 := by
  obtain ⟨a, rfl⟩ := (cochains X).moduleCat_homologyπ_surjective _ x
  rw [← classOf_val a, sq_classOf]
  have e : sqCochain i (val a) = 0 := by
    rw [sqCochain_eq]
    rw [Nat.sub_eq_zero_of_le h.le]
    exact cupI_zero_eq_zero (by omega) _ _
  rw [classOf_congr e, classOf_zero]

/-! ### Independence of the higher diagonals -/

/-- The cup-`i` product of singular cochains computed with a family `x` of higher
diagonals, evaluated in degree `n`. -/
def cupIWith (x : ℕ → (n : ℕ) → Steenrod.PC n) (i n : ℕ) {p q : ℕ} (a : Co X p) (b : Co X q) :
    Co X n :=
  vals.symm (Steenrod.cupWith x i (fam a) (fam b) n)

theorem closed_cupIWith_self {x : ℕ → (n : ℕ) → Steenrod.PC n}
    (hx : Steenrod.IsHigherDiagonals x) (j n : ℕ) {q : ℕ} (a : Co X q) (ha : d a = 0) :
    d (cupIWith x j n a a) = 0 := by
  apply vals.injective
  rw [vals_d, map_zero, cupIWith, LinearEquiv.apply_symm_apply]
  have e := congrFun (Steenrod.cobd_cupWith_self x hx.rel j (fam a) (cobd_fam_of_closed a ha))
    (n + 1)
  simpa using e

/-- A cocycle whose values are a coboundary of cochains on the singular set is
cohomologous to zero, in any degree. -/
theorem classOf_eq_zero_of_cobd {n : ℕ} (w : Co X n) (hw : d w = 0)
    (c : Steenrod.Cochains (sing X)) (e : vals w = Steenrod.cobd c n) : classOf w hw = 0 := by
  cases n with
  | zero =>
    have hw0 : w = 0 := vals.injective (by rw [e, map_zero]; rfl)
    rw [classOf_congr hw0, classOf_zero]
  | succ m => exact classOf_eq_zero_of rfl w hw c e

/-- **Independence of the higher diagonals.** For any system `x` of higher diagonals
(`Steenrod.IsHigherDiagonals`), the Steenrod square of `[a]` is the class of
`a ∪_{q-i} a` computed with `x`. So `sq` does not depend on the cone construction of
`Steenrod.diag`. -/
theorem sq_eq_cupIWith {x : ℕ → (n : ℕ) → Steenrod.PC n} (hx : Steenrod.IsHigherDiagonals x)
    (i : ℕ) {q : ℕ} (a : Co X q) (ha : d a = 0) :
    sq i (classOf a ha) =
      classOf (cupIWith x (q - i) (q + i) a a) (closed_cupIWith_self hx _ _ a ha) := by
  rw [sq_classOf]
  let c := Steenrod.cupWith (Steenrod.diff x Steenrod.diag) (q - i) (fam a) (fam a)
  let w : Co X (q + i) := vals.symm (Steenrod.cobd c (q + i))
  have hsum : sqCochain i a = cupIWith x (q - i) (q + i) a a + w := by
    apply vals.injective
    rw [map_add, vals_sqCochain, cupIWith, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, ← Steenrod.cupWith_add_cupWith hx
        Steenrod.isHigherDiagonals_diag _ _ (cobd_fam_of_closed a ha), Pi.add_apply,
      ← add_assoc, Steenrod.add_self_mod_two, zero_add]
  have hw : d w = 0 := by
    apply vals.injective
    rw [vals_d, map_zero, LinearEquiv.apply_symm_apply]
    exact congrFun (Steenrod.cobd_cobd c) (q + i + 1)
  rw [classOf_congr hsum, classOf_add _ _ (closed_cupIWith_self hx _ _ a ha) hw,
    classOf_eq_zero_of_cobd w hw c (LinearEquiv.apply_symm_apply _ _), add_zero]

/-! ### Composites -/

/-- A class moved along an equality of degrees. -/
def recast {m n : ℕ} (h : m = n) (x : Class X F m) : Class X F n := h ▸ x

theorem pull_recast (f : C(X,Y)) {m n : ℕ} (h : m = n) (x : Class Y F m) :
    pull f M n (recast h x) = recast h (pull f M m x) := by
  subst h; rfl

theorem recast_ne_zero {m n : ℕ} (h : m = n) {x : Class X F m} :
    recast h x ≠ 0 ↔ x ≠ 0 := by
  subst h; rfl

/-- The composite `Sq^{i₁} ⋯ Sq^{i_t}` for the list `[i₁, …, i_t]`, so `Sq^{i_t}` is
applied first. -/
def sqs (is : List ℕ) {q : ℕ} (x : Class X F q) : Class X F (q + is.sum) :=
  match is with
  | [] => x
  | i :: is => recast (by rw [List.sum_cons]; omega) (sq i (sqs is x))

/-- Composites of Steenrod squares are natural. -/
theorem sqs_natural (f : C(X,Y)) (is : List ℕ) {q : ℕ} (x : Class Y F q) :
    pull f M (q + is.sum) (sqs is x) = sqs is (pull f M q x) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [sqs]
    rw [pull_recast, sq_natural, ih]

end TopologicalFLM.Geometry.CupOne

namespace TopologicalFLM.Postnikov

open TopologicalFLM.Geometry TopologicalFLM.Geometry.CupOne

variable {V : Type} [Fintype V] (K : AbstractSimplicialComplex V) {r : ℕ}

/-- **The Steenrod-square example after Corollary 24.** If `α ∈ H^q(K; F₂)` with
`q ≤ r` and `Sq^{i₁} ⋯ Sq^{i_t} α ≠ 0`, then `q + i₁ + ⋯ + i_t ≤ C_r log² N`. -/
theorem steenrod_bound (hn : 2 ≤ Fintype.card V) {q : ℕ} (hq : q ≤ r) (is : List ℕ)
    (α : Class K.Realization F q) (h : sqs is α ≠ 0) :
    Estimates r (q + is.sum) (Fintype.card V) :=
  natural_operation K hn (I := Unit) (fun _ => M) M (fun _ => q) (fun _ => hq)
    (fun _ _ _ v => sqs is (v ())) (fun _ _ _ _ _ _ f v => sqs_natural f is (v ()))
    (fun _ => α) h

end TopologicalFLM.Postnikov
