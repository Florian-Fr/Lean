module

public import TopComb.SerreGeneralGroups.ChartSystem
public import TauCeti.AlgebraicTopology.SimplexCategory.Subinterval

/-!
# Products of cochains of the base with cochains of the total space

Let `π : E → B` be a map of simplicial sets and `D ⊆ E` a subcomplex. A cochain `a` of degree `p` of
`B` and a cochain `z` of degree `q` of `(E, D)` have the product
`ρ ↦ a (π (front `p`-face of ρ)) · z (back `q`-face of ρ)` (`TopComb.baseProduct`). If `a` vanishes
on the degenerate simplices, the product lies in `F^p`. For a chart over a `p`-simplex `σ` and a
cocycle `z` the class of the product is `a(σ)` times the restriction of the class of `z` to the
fibre (`TopComb.ChartSystem.valueClass_baseProduct`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex

namespace TopComb

variable {k : Type} [CommRing k]

/-! ### Front and back faces -/

section Faces

variable {K L B : SSet.{0}}

/-- The front face of dimension `p` of a simplex. -/
def simplexFront {n : ℕ} (p : ℕ) (h : p ≤ n) (σ : K _⦋n⦌) : K _⦋p⦌ :=
  K.map (SimplexCategory.subinterval 0 p (by omega)).op σ

/-- The back face of dimension `q` of a simplex that begins with the vertex `p`. -/
def simplexBack {n : ℕ} (p q : ℕ) (h : p + q ≤ n) (σ : K _⦋n⦌) : K _⦋q⦌ :=
  K.map (SimplexCategory.subinterval p q h).op σ

theorem simplexFront_app (f : K ⟶ L) {n : ℕ} (p : ℕ) (h : p ≤ n) (σ : K _⦋n⦌) :
    simplexFront p h (f.app (op ⦋n⦌) σ) = f.app (op ⦋p⦌) (simplexFront p h σ) :=
  (NatTrans.naturality_apply f (SimplexCategory.subinterval 0 p (by omega)).op σ).symm

theorem map_map_eq {l m m' n : ℕ} {f : ⦋l⦌ ⟶ ⦋m⦌} {g : ⦋m⦌ ⟶ ⦋n⦌} {f' : ⦋l⦌ ⟶ ⦋m'⦌}
    {g' : ⦋m'⦌ ⟶ ⦋n⦌} (h : f ≫ g = f' ≫ g') (σ : K _⦋n⦌) :
    K.map f.op (K.map g.op σ) = K.map f'.op (K.map g'.op σ) := by
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, h]

theorem map_map_eq_map {l m n : ℕ} {f : ⦋l⦌ ⟶ ⦋m⦌} {g : ⦋m⦌ ⟶ ⦋n⦌} {f' : ⦋l⦌ ⟶ ⦋n⦌}
    (h : f ≫ g = f') (σ : K _⦋n⦌) : K.map f.op (K.map g.op σ) = K.map f'.op σ := by
  rw [← Functor.map_comp_apply, ← op_comp, h]

/-- The product of a cochain `a` of degree `p` and a cochain `z` of degree `q` by front and back
faces. -/
def faceProduct (p q n : ℕ) (h : p + q = n) (a : K _⦋p⦌ → k) (z : K _⦋q⦌ → k) : K _⦋n⦌ → k :=
  fun σ ↦ a (simplexFront p (by omega) σ) * z (simplexBack p q (by omega) σ)

/-- **The Leibniz rule** for the product by front and back faces. -/
theorem simplexCobd_faceProduct {p q n : ℕ} (h : p + q = n) (a : K _⦋p⦌ → k) (z : K _⦋q⦌ → k) :
    simplexCobd K n (faceProduct p q n h a z) =
      faceProduct (p + 1) q (n + 1) (by omega) (simplexCobd K p a) z +
        (-1 : ℤ) ^ p • faceProduct p (q + 1) (n + 1) (by omega) a (simplexCobd K q z) := by
  funext σ
  subst h
  let A := a (simplexFront p (by omega) σ)
  let Z := z (simplexBack (p + 1) q (by omega) σ)
  have h₁ (i : Fin (p + 1)) (j : Fin (p + q + 2)) (hij : (j : ℕ) = i) :
      faceProduct p q (p + q) rfl a z (K.δ j σ) =
        a (K.δ i.castSucc (simplexFront (p + 1) (by omega) σ)) * Z := by
    refine congrArg₂ (fun x y ↦ a x * z y) (map_map_eq ?_ σ) (map_map_eq_map ?_ σ)
    · exact (SimplexCategory.δ_comp_subinterval_zero i.castSucc j (by simp [hij]) (by omega)).symm
    · exact SimplexCategory.subinterval_comp_δ_of_le j (by omega) (by omega)
  have h₂ (i : Fin (q + 1)) (j : Fin (p + q + 2)) (hij : (j : ℕ) = p + 1 + i) :
      faceProduct p q (p + q) rfl a z (K.δ j σ) =
        A * z (K.δ i.succ (simplexBack p (q + 1) (by omega) σ)) := by
    refine congrArg₂ (fun x y ↦ a x * z y) (map_map_eq_map ?_ σ) (map_map_eq ?_ σ)
    · exact SimplexCategory.subinterval_zero_comp_δ_of_lt j (by omega) (by omega)
    · exact (SimplexCategory.δ_succ_comp_subinterval i j hij.symm (by omega)).symm
  have h₃ : a (K.δ (Fin.last (p + 1)) (simplexFront (p + 1) (by omega) σ)) = A :=
    congrArg a (map_map_eq_map (SimplexCategory.δ_last_comp_subinterval_zero (by omega)) σ)
  have h₄ : z (K.δ 0 (simplexBack p (q + 1) (by omega) σ)) = Z :=
    congrArg z (map_map_eq_map (SimplexCategory.δ_zero_comp_subinterval (by omega)) σ)
  have e : p + 1 + (q + 1) = p + q + 2 := by omega
  have hl : simplexCobd K (p + q) (faceProduct p q (p + q) rfl a z) σ =
      ∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) •
          (a (K.δ i.castSucc (simplexFront (p + 1) (by omega) σ)) * Z) +
        ∑ i : Fin (q + 1), (-1 : ℤ) ^ (p + 1 + i : ℕ) •
          (A * z (K.δ i.succ (simplexBack p (q + 1) (by omega) σ))) := by
    rw [simplexCobd_apply, ← (finCongr e).sum_comp, Fin.sum_univ_add]
    refine congrArg₂ _ (Finset.sum_congr rfl fun i _ ↦ ?_) (Finset.sum_congr rfl fun i _ ↦ ?_)
    · rw [h₁ i _ rfl]
      rfl
    · rw [h₂ i _ rfl]
      rfl
  have hr : (faceProduct (p + 1) q (p + q + 1) (by omega) (simplexCobd K p a) z +
      (-1 : ℤ) ^ p • faceProduct p (q + 1) (p + q + 1) (by omega) a (simplexCobd K q z)) σ =
        (∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
          a (K.δ i (simplexFront (p + 1) (by omega) σ))) * Z + (-1 : ℤ) ^ p •
            (A * ∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) •
              z (K.δ i (simplexBack p (q + 1) (by omega) σ))) := rfl
  rw [hl, hr, Fin.sum_univ_castSucc (n := p + 1), h₃, Fin.sum_univ_succ (n := q + 1), h₄, add_mul,
    mul_add, smul_add, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
  have h₅ (i : Fin (q + 1)) : (-1 : ℤ) ^ (p + 1 + i : ℕ) •
      (A * z (K.δ i.succ (simplexBack p (q + 1) (by omega) σ))) = (-1 : ℤ) ^ p •
        (A * (-1 : ℤ) ^ (i.succ : ℕ) • z (K.δ i.succ (simplexBack p (q + 1) (by omega) σ))) := by
    rw [mul_smul_comm, smul_smul, ← pow_add, Fin.val_succ]
    congr 2
    omega
  rw [Finset.sum_congr rfl fun i _ ↦ h₅ i]
  have h₆ : (-1 : ℤ) ^ ((Fin.last (p + 1) : Fin (p + 2)) : ℕ) • (A * Z) +
      (-1 : ℤ) ^ p • (A * (-1 : ℤ) ^ ((0 : Fin (q + 2)) : ℕ) • Z) = 0 := by
    rw [Fin.val_last, Fin.val_zero, pow_zero, one_smul, pow_succ, mul_neg_one, neg_smul,
      neg_add_cancel]
  simp only [smul_mul_assoc, Fin.val_castSucc] at h₆ ⊢
  have h₇ (x u v y : k) (huv : u + v = 0) : x + y = x + u + (v + y) := by
    rw [add_assoc, ← add_assoc u, huv, zero_add]
  exact h₇ _ _ _ _ h₆

end Faces

/-! ### Products with cochains of the base -/

section Base

variable {P : SSetPair.{0}} {B : SSet.{0}} (π : P.right ⟶ B)

/-- The product `π^* a ⌣ z` of a cochain `a` of degree `p` of the base and a cochain `z` of degree
`q` of the total space. -/
def baseProduct (p q n : ℕ) (h : p + q = n) (a : B _⦋p⦌ → k) (z : P.right _⦋q⦌ → k) :
    P.right _⦋n⦌ → k :=
  faceProduct p q n h (a ∘ π.app (op ⦋p⦌)) z

variable {π} {p q n : ℕ} (h : p + q = n)

theorem baseProduct_apply (a : B _⦋p⦌ → k) (z : P.right _⦋q⦌ → k) (ρ : P.right _⦋n⦌) :
    baseProduct π p q n h a z ρ =
      a (simplexFront p (by omega) (π.app _ ρ)) * z (simplexBack p q (by omega) ρ) := by
  rw [simplexFront_app]
  rfl

theorem baseProduct_add_left (a a' : B _⦋p⦌ → k) (z : P.right _⦋q⦌ → k) :
    baseProduct π p q n h (a + a') z = baseProduct π p q n h a z + baseProduct π p q n h a' z :=
  funext fun _ ↦ add_mul _ _ _

theorem baseProduct_smul_left (r : k) (a : B _⦋p⦌ → k) (z : P.right _⦋q⦌ → k) :
    baseProduct π p q n h (r • a) z = r • baseProduct π p q n h a z :=
  funext fun _ ↦ mul_assoc _ _ _

theorem baseProduct_zero_left (z : P.right _⦋q⦌ → k) : baseProduct π p q n h 0 z = 0 :=
  funext fun _ ↦ zero_mul _

theorem simplexCobd_baseProduct (a : B _⦋p⦌ → k) (z : P.right _⦋q⦌ → k) :
    simplexCobd _ n (baseProduct π p q n h a z) =
      baseProduct π (p + 1) q (n + 1) (by omega) (simplexCobd B p a) z +
        (-1 : ℤ) ^ p • baseProduct π p (q + 1) (n + 1) (by omega) a (simplexCobd _ q z) := by
  rw [baseProduct, simplexCobd_faceProduct, simplexCobd_comp]
  rfl

/-- The coboundary of the product with a cocycle. -/
theorem simplexCobd_baseProduct_cocycle (a : B _⦋p⦌ → k) {z : P.right _⦋q⦌ → k}
    (hz : simplexCobd _ q z = 0) : simplexCobd _ n (baseProduct π p q n h a z) =
      baseProduct π (p + 1) q (n + 1) (by omega) (simplexCobd B p a) z := by
  rw [simplexCobd_baseProduct, hz]
  have h₀ : baseProduct π p (q + 1) (n + 1) (by omega) a (0 : P.right _⦋q + 1⦌ → k) = 0 :=
    funext fun _ ↦ mul_zero _
  rw [h₀, smul_zero, add_zero]

/-- A cochain is normalized if it vanishes on the degenerate simplices. -/
def IsNormalizedCochain (a : B _⦋p⦌ → k) : Prop := ∀ σ ∈ B.degenerate p, a σ = 0

theorem degenerate_of_mem_skeleton {σ : B _⦋p⦌} (hσ : σ ∈ (B.skeleton p).obj (op ⦋p⦌)) :
    σ ∈ B.degenerate p := by
  by_contra h'
  exact lt_irrefl p ((B.mem_skeleton_obj_iff_of_nonDegenerate ⟨σ, h'⟩ p).1 hσ)

theorem vanishesOn_baseProduct {a : B _⦋p⦌ → k} (ha : IsNormalizedCochain a)
    {z : P.right _⦋q⦌ → k} (hz : VanishesOn (pairSub P) z) :
    VanishesOn (stageSub π p) (baseProduct π p q n h a z) := by
  intro ρ hρ
  rw [baseProduct_apply]
  rcases mem_stageSub.1 hρ with h' | h'
  · refine (congrArg (· * _) (ha _ (degenerate_of_mem_skeleton ((B.skeleton p).map _ h')))).trans ?_
    exact zero_mul _
  · refine (congrArg (_ * ·) (hz _ ((pairSub P).map _ h'))).trans ?_
    exact mul_zero _

theorem baseProduct_mem_relCocycles {a : B _⦋p⦌ → k} (ha : simplexCobd B p a = 0)
    {z : P.right _⦋q⦌ → k} (hz : z ∈ relCocycles k P q) :
    baseProduct π p q n h a z ∈ relCocycles k P n := by
  refine ⟨fun ρ hρ ↦ ?_, ?_⟩
  · exact (congrArg (_ * ·) (hz.1 _ ((pairSub P).map _ hρ))).trans (mul_zero _)
  · rw [simplexCobd_baseProduct_cocycle h a hz.2, ha, baseProduct_zero_left]

theorem baseProduct_mem_filteredCochains {a : B _⦋p⦌ → k} (ha : IsNormalizedCochain a)
    (ha' : IsNormalizedCochain (simplexCobd B p a)) {z : P.right _⦋q⦌ → k}
    (hz : z ∈ relCocycles k P q) :
    baseProduct π p q n h a z ∈ filteredCochains k π 1 p n := by
  refine ⟨vanishesOn_baseProduct h ha hz.1, ?_⟩
  rw [simplexCobd_baseProduct_cocycle h a hz.2]
  exact vanishesOn_baseProduct _ ha' hz.1

/-- The product with a normalized cocycle of the base, as an element of `F^p` with coboundary in
`F^{p + 1}`. -/
def productElt {a : B _⦋p⦌ → k} (ha : IsNormalizedCochain a)
    (ha' : IsNormalizedCochain (simplexCobd B p a)) (z : relCocycles k P q) :
    filteredCochains k π 1 p n :=
  ⟨baseProduct π p q n h a z.1, baseProduct_mem_filteredCochains h ha ha' z.2⟩

/-! ### The class of a product for a chart -/

theorem isFullFront_iff {p n : ℕ} {α : (Δ[p] : SSet.{0}) _⦋n⦌} (hpn : p ≤ n) : IsFullFront hpn α ↔
    SimplexCategory.subinterval 0 p ((zero_add p).trans_le hpn) ≫ stdSimplex.objEquiv α =
      𝟙 ⦋p⦌ := by
  constructor
  · intro H
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
    exact H i
  · intro H i
    exact congrArg (fun f : ⦋p⦌ ⟶ ⦋p⦌ ↦ f.toOrderHom i) H

/-- A simplex that is mapped by an operator other than the identity of the same dimension is
degenerate. -/
theorem map_mem_degenerate {f : ⦋p⦌ ⟶ ⦋p⦌} (hf : f ≠ 𝟙 _) (σ : B _⦋p⦌) :
    B.map f.op σ ∈ B.degenerate p := by
  by_contra h'
  have := B.mono_of_nonDegenerate ⟨_, h'⟩ f σ rfl
  exact hf (SimplexCategory.eq_id_of_mono f)

namespace ChartSystem

variable {Q : SSetPair.{0}} {G : Type} {act : G → (Q ⟶ Q)} (S : ChartSystem k π act)

/-- The last vertex of a simplex. -/
def lastVertex (e : S.total _⦋p⦌) : S.total _⦋0⦌ :=
  S.total.map (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p)).op e

/-- The pullback of a product under a chart. -/
theorem pull_baseProduct (e : S.total _⦋p⦌) {a : B _⦋p⦌ → k} (ha : IsNormalizedCochain a)
    (z : P.right _⦋q⦌ → k) : (S.chart e).pull (baseProduct π p q n h a z) =
      a (S.proj.app _ e) • backCochain p q n h
        (fun f ↦ z ((S.chart (S.lastVertex e)).toHom.app _ (stdSimplex.const 0 0 _, f))) := by
  funext x
  have hpn : p ≤ n := by omega
  have h₁ : simplexFront p hpn (π.app _ ((S.chart e).toHom.app _ x)) =
      B.map (SimplexCategory.subinterval 0 p (by omega) ≫ stdSimplex.objEquiv x.1).op
        (S.proj.app _ e) := by
    rw [(S.chart e).over, op_comp, Functor.map_comp_apply]
    rfl
  refine (baseProduct_apply h a z _).trans ?_
  rw [h₁, Pi.smul_apply, smul_eq_mul]
  by_cases hx : IsFullFront hpn x.1
  · refine Eq.trans ?_ (congrArg (_ * ·) (backCochain_of_isFullFront h _ hx).symm)
    rw [(isFullFront_iff hpn).1 hx, op_id, Functor.map_id_apply]
    refine congrArg (_ * ·) (congrArg z ?_)
    refine (NatTrans.naturality_apply (S.chart e).toHom
      (SimplexCategory.subinterval p q h.le).op x).symm.trans ?_
    rw [lastVertex, S.chart_map]
    refine congrArg ((S.chart e).toHom.app (op ⦋q⦌)) (Prod.ext ?_ rfl)
    refine SSet.stdSimplex.ext _ _ fun i ↦ ?_
    have h₂ : Fin.last p ≤ x.1 ((SimplexCategory.subinterval p q h.le).toOrderHom i) := by
      refine (hx (Fin.last p)).symm.le.trans (stdSimplex.monotone_apply x.1 (Fin.le_def.2 ?_))
      have := SimplexCategory.val_subinterval_toOrderHom_apply p q h.le i
      simp only [Fin.val_castLE, Fin.val_last]
      omega
    exact Fin.last_le_iff.1 h₂
  · refine Eq.trans ?_ (congrArg (_ * ·) (backCochain_of_not h _ hx).symm)
    rw [ha _ (map_mem_degenerate (fun h' ↦ hx ((isFullFront_iff hpn).2 h')) _), zero_mul, mul_zero]

/-- **The class of a product** `π^* a ⌣ z` for a chart over the `p`-simplex `σ` is `a(σ)` times the
restriction of the class of the cocycle `z` to the fibre. -/
theorem valueClass_baseProduct {e₀ : S.total _⦋0⦌} {j : Q ⟶ P} (hj : S.IsFibre e₀ j)
    (e : S.total _⦋p⦌) {a : B _⦋p⦌ → k} (ha : IsNormalizedCochain a)
    (ha' : IsNormalizedCochain (simplexCobd B p a)) (z : relCocycles k P q) :
    (S.chart e).valueClass h (productElt h ha ha' z) =
      a (S.proj.app _ e) • relPullback k j q (relClass k P q z) := by
  let z' : filteredCochains k π 2 0 q := ⟨z.1, relCocycles_le_filteredCochains 2 q z.2⟩
  have h₁ : (S.chart (S.lastVertex e)).valueClass (zero_add q) (toOne one_le_two z') =
      relPullback k j q (relClass k P q z) :=
    (S.valueClass_eq_of_mem_two (S.lastVertex e) e₀ z').trans (S.valueClass_cocycle hj z)
  rw [← h₁, SimplexChart.valueClass_apply, SimplexChart.valueClass_apply]
  refine Eq.trans ?_ ((relClass k Q q).map_smul _ _)
  refine congrArg _ (Subtype.ext ?_)
  change shuffleValue p q n h ((S.chart e).pull (baseProduct π p q n h a z.1)) =
    a (S.proj.app _ e) • shuffleValue 0 q q (zero_add q) ((S.chart (S.lastVertex e)).pull z.1)
  rw [S.pull_baseProduct h e ha z.1, (shuffleValue p q n h).map_smul, shuffleValue_backCochain]
  refine congrArg (a (S.proj.app _ e) • ·) (funext fun f ↦ ?_)
  exact (shuffleValue_zero_left (k := k) q (zero_add q)
    ((S.chart (S.lastVertex e)).pull z.1) f).symm

end ChartSystem

end Base

end TopComb
