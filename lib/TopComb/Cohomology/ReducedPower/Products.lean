module

public import TopComb.Cohomology.ReducedPower.Multilinear
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Products of cocycles and of operations

* `ReducedPower.seg a s m`: the segment `x ↦ s + x` of length `a` in `{0, …, m}`.
* `ReducedPower.cup`: the cup product of cochains of the standard simplices, with the Leibniz rule
  `ReducedPower.cochainD_cup`, and `ReducedPower.cupCocycles` for cocycles.
* `ReducedPower.cupPower`: the product of a sequence of cocycles.
* `ReducedPower.topOperation`: the multilinear operation `(c_s) ↦ ∏ₛ c_s` on the cocycles of
  degree `k`, indexed by `ZMod p`; it is a cocycle of degree `p * k`.
* `ReducedPower.cross`: the exterior product of multilinear operations, with the Leibniz rule
  `ReducedPower.d_cross`.
-/

noncomputable section

open Finset

namespace TopComb.ReducedPower

/-! ### Segments -/

/-- **The segment** `x ↦ s + x`, cut off at `m`. -/
def seg (a s m : ℕ) : Cell a m where
  toFun x := ⟨min (s + x.1) m, by omega⟩
  monotone' x y h := by
    have h' : x.1 ≤ y.1 := h
    exact Fin.mk_le_mk.2 (by omega)

theorem seg_val (a s m : ℕ) (x : Fin (a + 1)) : (seg a s m x).1 = min (s + x.1) m :=
  rfl

theorem seg_self (m : ℕ) : seg m 0 m = OrderHom.id :=
  cell_ext fun x => by
    rw [seg_val]
    simp only [OrderHom.id_coe, id_eq]
    omega

theorem seg_comp_seg {a b m s t : ℕ} (h : t + a ≤ b) :
    (seg b s m).comp (seg a t b) = seg a (s + t) m :=
  cell_ext fun x => by
    rw [cell_comp_val, seg_val, seg_val, seg_val]
    omega

theorem face_comp_seg_of_le {a s m j : ℕ} (h : s + a ≤ m) (hj : j ≤ s) :
    (face m j).comp (seg a s m) = seg a (s + 1) (m + 1) :=
  cell_ext fun x => by
    rw [cell_comp_val, face_val, seg_val, seg_val]
    split_ifs <;> omega

theorem face_comp_seg_of_gt {a s m j : ℕ} (h : s + a ≤ m) (hj : s + a < j) :
    (face m j).comp (seg a s m) = seg a s (m + 1) :=
  cell_ext fun x => by
    rw [cell_comp_val, face_val, seg_val, seg_val]
    split_ifs <;> omega

theorem seg_comp_face {a s m i : ℕ} (h : s + a ≤ m) :
    (seg (a + 1) s (m + 1)).comp (face a i) = (face m (s + i)).comp (seg a s m) :=
  cell_ext fun x => by
    rw [cell_comp_val, cell_comp_val, face_val, seg_val, seg_val, face_val]
    split_ifs <;> omega

/-- **The alternating sum of a product over the faces**: `t` are the terms on the faces, `u` those
with the faces of the first and `v` those with the faces of the second factor. -/
theorem leibniz_sum {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] (a b : ℕ)
    (t u v : ℕ → A) (hu : ∀ j ≤ a, t j = u j) (hv : ∀ i ≤ b, t (a + 1 + i) = v (i + 1))
    (h : u (a + 1) = v 0) :
    ∑ j ∈ range (a + b + 2), (-1 : R) ^ j • t j = ∑ j ∈ range (a + 2), (-1 : R) ^ j • u j +
      (-1 : R) ^ a • ∑ i ∈ range (b + 2), (-1 : R) ^ i • v i := by
  rw [show a + b + 2 = (a + 1) + (b + 1) by ring, sum_range_add, sum_range_succ _ (a + 1),
    sum_range_succ' _ (b + 1), h, pow_zero, one_smul, smul_add, smul_sum,
    sum_congr rfl fun j hj => by rw [hu j (by rw [mem_range] at hj; omega)]]
  have e : ∑ i ∈ range (b + 1), (-1 : R) ^ (a + 1 + i) • t (a + 1 + i) =
      ∑ i ∈ range (b + 1), (-1 : R) ^ a • (-1 : R) ^ (i + 1) • v (i + 1) :=
    sum_congr rfl fun i hi => by
      rw [hv i (by rw [mem_range] at hi; omega), smul_smul, ← pow_add]
      congr 2
      ring
  rw [e, pow_succ, mul_neg_one, neg_smul]
  abel

/-! ### The cup product -/

variable {F : Type} [CommRing F]

/-- **The cup product** of cochains of a standard simplex. -/
def cup {a b n m : ℕ} (_h : a + b = n) :
    (Cell a m → F) →ₗ[F] (Cell b m → F) →ₗ[F] (Cell n m → F) :=
  LinearMap.mk₂ F (fun x y μ => x (μ.comp (seg a 0 n)) * y (μ.comp (seg b a n)))
    (fun _ _ _ => funext fun _ => add_mul _ _ _)
    (fun _ _ _ => funext fun _ => mul_assoc _ _ _)
    (fun _ _ _ => funext fun _ => mul_add _ _ _)
    (fun _ _ _ => funext fun _ => mul_left_comm _ _ _)

theorem cup_apply {a b n m : ℕ} (h : a + b = n) (x : Cell a m → F) (y : Cell b m → F)
    (μ : Cell n m) : cup h x y μ = x (μ.comp (seg a 0 n)) * y (μ.comp (seg b a n)) :=
  rfl

theorem cup_map {a b n m m' : ℕ} (h : a + b = n) (f : Cell m m') (x : Cell a m' → F)
    (y : Cell b m' → F) :
    cup h ((cochains F a).map f x) ((cochains F b).map f y) = (cochains F n).map f (cup h x y) :=
  rfl

/-- **The Leibniz rule** for the cup product. -/
theorem cochainD_cup {a b n m : ℕ} (h : a + b = n) (x : Cell a m → F) (y : Cell b m → F) :
    cochainD F n m (cup h x y) = cup (show a + 1 + b = n + 1 by omega) (cochainD F a m x) y +
      (-1 : F) ^ a • cup (show a + (b + 1) = n + 1 by omega) x (cochainD F b m y) := by
  subst h
  funext μ
  have key := leibniz_sum (R := F) a b
    (fun j => x ((μ.comp (face (a + b) j)).comp (seg a 0 (a + b))) *
      y ((μ.comp (face (a + b) j)).comp (seg b a (a + b))))
    (fun j => x ((μ.comp (seg (a + 1) 0 (a + b + 1))).comp (face a j)) *
      y (μ.comp (seg b (a + 1) (a + b + 1))))
    (fun j => x (μ.comp (seg a 0 (a + b + 1))) *
      y ((μ.comp (seg (b + 1) a (a + b + 1))).comp (face b j)))
    (fun j hj => by
      rw [OrderHom.comp_assoc, OrderHom.comp_assoc, OrderHom.comp_assoc,
        face_comp_seg_of_le le_rfl hj, seg_comp_face (by omega), Nat.zero_add])
    (fun i hi => by
      rw [OrderHom.comp_assoc, OrderHom.comp_assoc, OrderHom.comp_assoc,
        face_comp_seg_of_gt (by omega) (by omega), seg_comp_face le_rfl,
        show a + 1 + i = a + (i + 1) by ring])
    (by
      rw [OrderHom.comp_assoc, OrderHom.comp_assoc, seg_comp_face (by omega),
        seg_comp_face le_rfl, face_comp_seg_of_gt (by omega) (by omega),
        face_comp_seg_of_le le_rfl (by omega)])
  refine Eq.trans ?_ (key.trans (congrArg₂ (· + ·) ?_ (congrArg _ ?_)))
  · rfl
  · rw [cup_apply, cochainD_apply, sum_mul]
    exact sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  · rw [cup_apply, cochainD_apply, mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _

/-- **The cup product of cocycles** of a standard simplex. -/
def cupCocycles {a b n m : ℕ} (h : a + b = n) :
    (cocycles F a).obj m →ₗ[F] (cocycles F b).obj m →ₗ[F] (cocycles F n).obj m :=
  LinearMap.mk₂ F
    (fun x y => ⟨cup h x.1 y.1, LinearMap.mem_ker.2 (by
      rw [cochainD_cup, LinearMap.mem_ker.1 x.2, LinearMap.mem_ker.1 y.2, map_zero, map_zero,
        smul_zero, add_zero, LinearMap.zero_apply])⟩)
    (fun _ _ _ => Subtype.ext (LinearMap.map_add₂ _ _ _ _))
    (fun _ _ _ => Subtype.ext (LinearMap.map_smul₂ _ _ _ _))
    (fun _ _ _ => Subtype.ext (map_add _ _ _))
    (fun _ _ _ => Subtype.ext (map_smul _ _ _))

theorem cupCocycles_val {a b n m : ℕ} (h : a + b = n) (x : (cocycles F a).obj m)
    (y : (cocycles F b).obj m) : (cupCocycles h x y).1 = cup h x.1 y.1 :=
  rfl

theorem cupCocycles_map {a b n m m' : ℕ} (h : a + b = n) (f : Cell m m')
    (x : (cocycles F a).obj m') (y : (cocycles F b).obj m') :
    cupCocycles h ((cocycles F a).map f x) ((cocycles F b).map f y) =
      (cocycles F n).map f (cupCocycles h x y) :=
  rfl

/-- **The product of a sequence of cochains** `x 0, …, x (N − 1)` of degree `k`. -/
def cupPower (k N : ℕ) {m : ℕ} (x : ℕ → Cell k m → F) : Cell (N * k) m → F :=
  fun μ => ∏ i ∈ range N, x i (μ.comp (seg k (i * k) (N * k)))

theorem cupPower_succ (k N : ℕ) {m : ℕ} (x : ℕ → Cell k m → F) :
    cupPower k (N + 1) x = cup (Nat.succ_mul N k).symm (cupPower k N x) (x N) := by
  funext μ
  rw [cupPower, prod_range_succ, cup_apply, cupPower]
  refine congrArg (· * _) (prod_congr rfl fun i hi => congrArg (x i) ?_)
  rw [mem_range] at hi
  have h : i * k + k ≤ N * k := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right k hi
  rw [OrderHom.comp_assoc, seg_comp_seg h, Nat.zero_add]

theorem cupPower_zero (k : ℕ) {m : ℕ} (x : ℕ → Cell k m → F) : cupPower k 0 x = fun _ => 1 :=
  rfl

/-- The product of cocycles is a cocycle. -/
theorem cochainD_cupPower (k N : ℕ) {m : ℕ} {x : ℕ → Cell k m → F}
    (hx : ∀ i, cochainD F k m (x i) = 0) : cochainD F (N * k) m (cupPower k N x) = 0 := by
  induction N with
  | zero =>
    funext μ
    have h : ∑ j ∈ range (0 * k + 2), (-1 : F) ^ j * (1 : F) = 0 := by
      rw [Nat.zero_mul, sum_range_succ, sum_range_one]
      ring
    exact h
  | succ N ih =>
    rw [cupPower_succ, cochainD_cup, ih, hx, map_zero, map_zero, smul_zero, add_zero,
      LinearMap.zero_apply]

/-! ### The top operation -/

variable (F) in
/-- **The top operation** `(c_s)ₛ ↦ ∏ₛ c_s` of the cocycles of degree `k`, indexed by `ZMod p`. -/
def topOperation (p k : ℕ) [NeZero p] :
    (multi (cocycles F k) (CosimplicialModule.unit F) (ZMod p)).obj (p * k) :=
  (MultilinearMap.mkPiAlgebra F (ZMod p) F).compLinearMap fun s =>
    LinearMap.proj (seg k (s.val * k) (p * k)) ∘ₗ (LinearMap.ker (cochainD F k (p * k))).subtype

theorem prod_zmod {p : ℕ} [NeZero p] {A : Type*} [CommMonoid A] (f : ZMod p → ℕ → A) :
    ∏ s : ZMod p, f s s.val = ∏ i ∈ range p, f i i := by
  refine prod_nbij' (fun s => s.val) (fun i => (i : ZMod p)) ?_ ?_ ?_ ?_ ?_
  · exact fun s _ => mem_range.2 (ZMod.val_lt s)
  · exact fun i _ => mem_univ _
  · exact fun s _ => ZMod.natCast_zmod_val s
  · exact fun i hi => ZMod.val_cast_of_lt (mem_range.1 hi)
  · exact fun s _ => by rw [ZMod.natCast_zmod_val]

theorem topOperation_apply {p k : ℕ} [NeZero p] (c : ZMod p → (cocycles F k).obj (p * k)) :
    topOperation F p k c = cupPower k p (fun i => (c i).1) OrderHom.id :=
  prod_zmod fun s i => (c s).1 (seg k (i * k) (p * k))

/-- The top operation is a cocycle. -/
theorem d_topOperation (p k : ℕ) [NeZero p] :
    (multi (cocycles F k) (CosimplicialModule.unit F) (ZMod p)).d (p * k)
      (topOperation F p k) = 0 := by
  refine MultilinearMap.ext fun c => ?_
  refine (multi_d_apply _ _).trans ?_
  have h := congrFun (cochainD_cupPower k p (x := fun i => (c i).1)
    fun i => LinearMap.mem_ker.1 (c i).2) OrderHom.id
  refine Eq.trans (sum_congr rfl fun j _ => ?_) h
  exact congrArg ((-1 : F) ^ j * ·) (topOperation_apply _)

/-! ### The exterior product of operations -/

/-- **The exterior product** of multilinear operations of degrees `a` and `b`; it is meaningful for
`m = a + b`. -/
def cross (V W : SimplicialModule F) (ι : Type) (a b m : ℕ) :
    (multi V (CosimplicialModule.unit F) ι).obj a →ₗ[F]
      (multi W (CosimplicialModule.unit F) ι).obj b →ₗ[F]
        (multi V (multi W (CosimplicialModule.unit F) ι) ι).obj m :=
  LinearMap.mk₂ F
    (fun φ ψ => (LinearMap.toSpanSingleton F
      ((multi W (CosimplicialModule.unit F) ι).obj m)
      (ψ.compLinearMap fun _ => W.map (seg b a m))).compMultilinearMap
        (φ.compLinearMap fun _ => V.map (seg a 0 m)))
    (fun _ _ _ => MultilinearMap.ext fun _ => MultilinearMap.ext fun _ => add_mul _ _ _)
    (fun _ _ _ => MultilinearMap.ext fun _ => MultilinearMap.ext fun _ => mul_assoc _ _ _)
    (fun _ _ _ => MultilinearMap.ext fun _ => MultilinearMap.ext fun _ => mul_add _ _ _)
    (fun _ _ _ => MultilinearMap.ext fun _ => MultilinearMap.ext fun _ => mul_left_comm _ _ _)

variable {V W : SimplicialModule F} {ι : Type}

theorem cross_apply {a b m : ℕ} (φ : (multi V (CosimplicialModule.unit F) ι).obj a)
    (ψ : (multi W (CosimplicialModule.unit F) ι).obj b) (x : ι → V.obj m) (y : ι → W.obj m) :
    (cross V W ι a b m φ ψ x : MultilinearMap (RingHom.id F) (fun _ : ι => W.obj m) F) y =
      (φ fun i => V.map (seg a 0 m) (x i) : F) * (ψ fun i => W.map (seg b a m) (y i) : F) :=
  rfl

/-- **The Leibniz rule** for the exterior product. -/
theorem d_cross (a b : ℕ) (φ : (multi V (CosimplicialModule.unit F) ι).obj a)
    (ψ : (multi W (CosimplicialModule.unit F) ι).obj b) :
    (multi V (multi W (CosimplicialModule.unit F) ι) ι).d (a + b) (cross V W ι a b (a + b) φ ψ) =
      cross V W ι (a + 1) b (a + b + 1) ((multi V (CosimplicialModule.unit F) ι).d a φ) ψ +
        (-1 : F) ^ a • cross V W ι a (b + 1) (a + b + 1) φ
          ((multi W (CosimplicialModule.unit F) ι).d b ψ) := by
  refine MultilinearMap.ext fun x => MultilinearMap.ext fun y => ?_
  have key := leibniz_sum (R := F) a b
    (fun j => (φ fun i => V.map (seg a 0 (a + b)) (V.map (face (a + b) j) (x i)) : F) *
      (ψ fun i => W.map (seg b a (a + b)) (W.map (face (a + b) j) (y i)) : F))
    (fun j => (φ fun i => V.map (face a j) (V.map (seg (a + 1) 0 (a + b + 1)) (x i)) : F) *
      (ψ fun i => W.map (seg b (a + 1) (a + b + 1)) (y i) : F))
    (fun j => (φ fun i => V.map (seg a 0 (a + b + 1)) (x i) : F) *
      (ψ fun i => W.map (face b j) (W.map (seg (b + 1) a (a + b + 1)) (y i)) : F))
    (fun j hj => by
      simp only [← V.map_comp, ← W.map_comp]
      rw [face_comp_seg_of_le le_rfl hj, seg_comp_face (by omega), Nat.zero_add])
    (fun i hi => by
      simp only [← V.map_comp, ← W.map_comp]
      rw [face_comp_seg_of_gt (by omega) (by omega), seg_comp_face le_rfl,
        show a + 1 + i = a + (i + 1) by ring])
    (by
      simp only [← V.map_comp, ← W.map_comp]
      rw [seg_comp_face (by omega), seg_comp_face le_rfl,
        face_comp_seg_of_gt (by omega) (by omega), face_comp_seg_of_le le_rfl (by omega)])
  refine Eq.trans ?_ (key.trans (congrArg₂ (· + ·) ?_ (congrArg _ ?_)))
  · rw [multi_d_apply, sum_apply]
    rfl
  · rw [cross_apply, multi_d_apply]
    exact (sum_congr rfl fun j _ => (mul_assoc _ _ _).symm).trans (sum_mul _ _ _).symm
  · rw [cross_apply, multi_d_apply]
    exact (sum_congr rfl fun j _ => mul_left_comm _ _ _).trans (mul_sum _ _ _).symm

end TopComb.ReducedPower
