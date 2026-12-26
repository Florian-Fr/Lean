module

public import TopComb.ManifoldFaceNumbers.HomologyManifold
public import TopComb.ManifoldFaceNumbers.Socle

/-!
# Elimination of a variable and the degree map of a vertex link

Let `Θ` be a matrix of `d + 1` linear forms and `v` a vertex with `Θ_{0,v} ≠ 0`. Row operations
remove the variable `x_v` from the last `d` forms. The result is a system `Θ'` of `d` linear forms
in the other variables. If `Θ` is a linear system of parameters for the face ring of `L`, then `Θ'`
is one for the link of `v`, and multiplication by `x_v` identifies the degree map of the link with
the degree map of `L` on the star of `v`.

* `TopComb.ManifoldFaceNumbers.elimMatrix`, `TopComb.ManifoldFaceNumbers.elimVector`: the system
  `Θ'` and the corresponding values `t'`.
* `TopComb.ManifoldFaceNumbers.degreeMap_X_mul`: `deg_L(x_v q) = Θ_{0,v}⁻¹ deg_{lk v}(q)` for the
  polynomials `q` without the variable `x_v`, in characteristic two.
* `TopComb.ManifoldFaceNumbers.elimHom`: the substitution that eliminates `x_v`.
* `TopComb.ManifoldFaceNumbers.mem_of_reduction_elimHom_eq_zero`: a polynomial whose class in the
  reduction of the face ring of the link is zero has the class zero in the reduction of the face
  ring of the star.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.FaceRing TopComb.GTheorem

namespace TopComb.ManifoldFaceNumbers

variable {ι F : Type*} [Field F] {d : ℕ}

/-! ### Linear algebra -/

section Matrix

variable (Θ : Matrix (Fin (d + 1)) ι F) (t : Fin (d + 1) → F) (v : ι)

/-- The last `d` rows after the elimination of the column `v` by the first row. -/
def elimMatrix : Matrix (Fin d) ι F := fun i w => Θ i.succ w - Θ i.succ v / Θ 0 v * Θ 0 w

/-- The values after the elimination. -/
def elimVector : Fin d → F := fun i => t i.succ - Θ i.succ v / Θ 0 v * t 0

variable {Θ t v}

theorem elimMatrix_self (hv : Θ 0 v ≠ 0) (i : Fin d) : elimMatrix Θ v i v = 0 := by
  rw [elimMatrix, div_mul_cancel₀ _ hv, sub_self]

theorem det_facetMatrix_cons (hv : Θ 0 v ≠ 0) (g : Fin d → ι) :
    (facetMatrix Θ (Fin.cons v g)).det = Θ 0 v * (facetMatrix (elimMatrix Θ v) g).det := by
  let B : Matrix (Fin (d + 1)) (Fin (d + 1)) F := fun i b =>
    facetMatrix Θ (Fin.cons v g) i b -
      (Fin.cons 0 fun i => Θ i.succ v / Θ 0 v : Fin (d + 1) → F) i *
        facetMatrix Θ (Fin.cons v g) 0 b
  have hB0 : ∀ b, B 0 b = facetMatrix Θ (Fin.cons v g) 0 b := fun b => by simp [B]
  rw [Matrix.det_eq_of_forall_row_eq_smul_add_const (B := B)
    (Fin.cons 0 fun i => Θ i.succ v / Θ 0 v) 0 rfl fun i j => by rw [hB0]; simp only [B]; ring,
    Matrix.det_succ_column_zero, Finset.sum_eq_single 0]
  · rw [hB0, Fin.val_zero, pow_zero, one_mul]
    congr 1
  · intro i _ hi
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
    have : B j.succ 0 = 0 := by
      change Θ j.succ v - Θ j.succ v / Θ 0 v * Θ 0 v = 0
      rw [div_mul_cancel₀ _ hv, sub_self]
    rw [this, mul_zero, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

variable [DecidableEq ι] [Fintype ι]

omit [DecidableEq ι] in
theorem sum_elimMatrix_mul {x : ι → F} (hx : ∀ i, ∑ w, Θ i w * x w = t i) (i : Fin d) :
    ∑ w, elimMatrix Θ v i w * x w = elimVector Θ t v i := by
  rw [elimVector, ← hx, ← hx, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun w _ => by rw [elimMatrix]; ring

/-- The solution of `Θ x = t` with support in the image of `g` is unique. -/
theorem eq_facetPoint {n : ℕ} {Θ : Matrix (Fin n) ι F} {t : Fin n → F} {g : Fin n → ι}
    (hg : Function.Injective g) (hΘ : (facetMatrix Θ g).det ≠ 0) {x : ι → F}
    (h0 : ∀ w, (∀ a, g a ≠ w) → x w = 0) (hx : ∀ i, ∑ w, Θ i w * x w = t i) :
    x = facetPoint Θ t g := by
  have key : ∀ y : ι → F, (∀ w, (∀ a, g a ≠ w) → y w = 0) → (∀ i, ∑ w, Θ i w * y w = t i) →
      (facetMatrix Θ g).mulVec (y ∘ g) = t := fun y h1 h2 => funext fun i => by
    rw [← h2 i]
    exact Fintype.sum_of_injective g hg _ _ (fun w hw => by
      rw [h1 w fun a ha => hw ⟨a, ha⟩, mul_zero]) fun a => rfl
  have h1 := key x h0 hx
  have h2 := key _ (fun w hw => facetPoint_of_notMem hw) (sum_mul_facetPoint (t := t) hg hΘ)
  have h3 : x ∘ g - facetPoint Θ t g ∘ g = 0 := Matrix.eq_zero_of_mulVec_eq_zero hΘ (by
    rw [Matrix.mulVec_sub, h1, h2, sub_self])
  funext w
  by_cases hw : ∃ a, g a = w
  · obtain ⟨a, rfl⟩ := hw
    exact sub_eq_zero.mp (congrFun h3 a)
  · push Not at hw
    rw [h0 w hw, facetPoint_of_notMem hw]

theorem facetPoint_elimMatrix (hv : Θ 0 v ≠ 0) {g : Fin d → ι}
    (hg : Function.Injective (Fin.cons v g : Fin (d + 1) → ι))
    (hΘ : (facetMatrix Θ (Fin.cons v g)).det ≠ 0) :
    facetPoint (elimMatrix Θ v) (elimVector Θ t v) g =
      Function.update (facetPoint Θ t (Fin.cons v g)) v 0 := by
  have hdet := hΘ
  rw [det_facetMatrix_cons hv] at hdet
  refine (eq_facetPoint (fun a b h => Fin.succ_injective _ (hg (by simpa using h)))
    (mul_ne_zero_iff.mp hdet).2 (fun w hw => ?_) fun i => ?_).symm
  · by_cases hwv : w = v
    · subst hwv
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne hwv]
      refine facetPoint_of_notMem fun a => ?_
      cases a using Fin.cases with
      | zero => exact fun h => hwv h.symm
      | succ a => exact hw a
  · rw [← sum_elimMatrix_mul (sum_mul_facetPoint hg hΘ) i]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hwv : w = v
    · subst hwv
      rw [elimMatrix_self hv, zero_mul, zero_mul]
    · rw [Function.update_of_ne hwv]

/-- In characteristic two the terms of the degree map depend only on the set of vertices. -/
theorem facetPoint_eq_of_range_eq {n : ℕ} {Θ : Matrix (Fin n) ι F} {t : Fin n → F}
    {g g' : Fin n → ι} (hg : Function.Injective g) (hg' : Function.Injective g')
    (hΘ : (facetMatrix Θ g).det ≠ 0) (hΘ' : (facetMatrix Θ g').det ≠ 0)
    (h : Set.range g = Set.range g') : facetPoint Θ t g = facetPoint Θ t g' := by
  refine eq_facetPoint hg' hΘ' (fun w hw => facetPoint_of_notMem fun a ha => ?_)
    (sum_mul_facetPoint hg hΘ)
  obtain ⟨b, hb⟩ : w ∈ Set.range g' := h ▸ ⟨a, ha⟩
  exact hw b hb

theorem facetWeight_eq_of_range_eq [CharP F 2] {n : ℕ} {Θ : Matrix (Fin n) ι F} {t : Fin n → F}
    {g g' : Fin n → ι} (hg : Function.Injective g) (hg' : Function.Injective g')
    (hΘ : (facetMatrix Θ g).det ≠ 0) (hΘ' : (facetMatrix Θ g').det ≠ 0)
    (h : Set.range g = Set.range g') : facetWeight Θ t g = facetWeight Θ t g' := by
  have hdet : (facetMatrix Θ g).det = (facetMatrix Θ g').det :=
    det_submatrix_eq_of_range_eq Θ hg hg' h
  have himg : Finset.univ.image g = Finset.univ.image g' := by
    rw [← Finset.coe_inj]
    simpa using h
  rw [facetWeight, facetWeight, hdet, facetPoint_eq_of_range_eq hg hg' hΘ hΘ' h,
    ← Finset.prod_image (s := Finset.univ) (g := g) (f := facetPoint Θ t g')
      fun a _ b _ h => hg h, himg, Finset.prod_image fun a _ b _ h => hg' h]

theorem facetWeight_cons (hv : Θ 0 v ≠ 0) {g : Fin d → ι}
    (hg : Function.Injective (Fin.cons v g : Fin (d + 1) → ι))
    (hΘ : (facetMatrix Θ (Fin.cons v g)).det ≠ 0)
    (hx : facetPoint Θ t (Fin.cons v g : Fin (d + 1) → ι) v ≠ 0) :
    facetWeight Θ t (Fin.cons v g) * facetPoint Θ t (Fin.cons v g : Fin (d + 1) → ι) v =
      (Θ 0 v)⁻¹ * facetWeight (elimMatrix Θ v) (elimVector Θ t v) g := by
  have hgv : ∀ a, g a ≠ v := fun a h => by
    have := hg (a₁ := a.succ) (a₂ := 0) (by simpa using h)
    exact Fin.succ_ne_zero a this
  have h1 : ∏ a, facetPoint (elimMatrix Θ v) (elimVector Θ t v) g (g a) =
      ∏ a, facetPoint Θ t (Fin.cons v g : Fin (d + 1) → ι) (g a) :=
    Finset.prod_congr rfl fun a _ => by
      rw [facetPoint_elimMatrix hv hg hΘ, Function.update_of_ne (hgv a)]
  rw [facetWeight, facetWeight, h1, det_facetMatrix_cons hv, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [mul_inv, mul_inv]
  field_simp

end Matrix

/-! ### The degree map of the link -/

section Link

variable [DecidableEq ι] {Θ : Matrix (Fin (d + 1)) ι F} {t : Fin (d + 1) → F} {v : ι}
  {L : PreAbstractSimplicialComplex ι}

/-- The linear forms after the elimination form a system for the link. -/
theorem spansFace_elimMatrix (hv : Θ 0 v ≠ 0) {σ : Finset ι} (hσ : v ∉ σ)
    (h : SpansFace Θ (insert v σ)) : SpansFace (elimMatrix Θ v) σ := by
  obtain ⟨N, hN⟩ := spansFace_iff.mp h
  have key : ∀ a b : (insert v σ : Finset ι), ∑ i, N a i * Θ i b = if a = b then 1 else 0 :=
    fun a b => by
      have := congrFun (congrFun hN a) b
      rwa [Matrix.mul_apply, Matrix.one_apply] at this
  let j : σ → (insert v σ : Finset ι) := fun a => ⟨a, Finset.mem_insert_of_mem a.2⟩
  let v' : (insert v σ : Finset ι) := ⟨v, Finset.mem_insert_self v σ⟩
  refine spansFace_iff.mpr ⟨Matrix.of fun a i => N (j a) i.succ, ?_⟩
  ext a b
  have h1 := key (j a) (j b)
  have h2 := key (j a) v'
  have h3 : j a ≠ v' := fun h => hσ (by
    have h' : (a : ι) = v := congrArg Subtype.val h
    exact h' ▸ a.2)
  rw [ite_eq_right h3, Fin.sum_univ_succ] at h2
  rw [Fin.sum_univ_succ] at h1
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h4 : (if a = b then (1 : F) else 0) = if j a = j b then 1 else 0 :=
    if_congr ⟨fun h => h ▸ rfl, fun h => Subtype.ext
      (congrArg (fun x : (insert v σ : Finset ι) => (x : ι)) h)⟩ rfl rfl
  rw [h4, ← h1]
  have h5 : ∀ i : Fin d, N (j a) i.succ * elimMatrix Θ v i b = N (j a) i.succ * Θ i.succ b -
      Θ 0 b / Θ 0 v * (N (j a) i.succ * Θ i.succ v) := fun i => by
    rw [elimMatrix]
    ring
  change ∑ i : Fin d, N (j a) i.succ * elimMatrix Θ v i b = _
  simp only [h5]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  change N (j a) 0 * Θ 0 v + ∑ i : Fin d, N (j a) i.succ * Θ i.succ v = 0 at h2
  change _ = N (j a) 0 * Θ 0 b + ∑ i : Fin d, N (j a) i.succ * Θ i.succ b
  rw [eq_neg_of_add_eq_zero_right h2]
  field_simp
  ring

/-- The facet of `L` that contains `v` and a facet of the link of `v`. -/
def insertFacet (f : Facets (link L {v}) d) : Facets L (d + 1) :=
  ⟨insert v f.1, by
    obtain ⟨-, hdis, h⟩ := mem_link.mp f.2.1
    refine ⟨by rwa [Finset.insert_eq, Finset.union_comm], ?_⟩
    rw [Finset.card_insert_of_notMem (Finset.disjoint_singleton_right.mp hdis), f.2.2]⟩

theorem notMem_of_facets_link (f : Facets (link L {v}) d) : v ∉ f.1 :=
  Finset.disjoint_singleton_right.mp (mem_link.mp f.2.1).2.1

theorem injective_cons_facetList (f : Facets (link L {v}) d) :
    Function.Injective (Fin.cons v (facetList (link L {v}) d f) : Fin (d + 1) → ι) := by
  refine Fin.cons_injective_iff.mpr ⟨?_, facetList_injective f⟩
  rintro ⟨a, ha⟩
  have h1 : facetList (link L {v}) d f a ∈ Finset.univ.image (facetList (link L {v}) d f) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ a)
  rw [ha, image_facetList f] at h1
  exact notMem_of_facets_link f h1

theorem range_facetList_insertFacet (f : Facets (link L {v}) d) :
    Set.range (facetList L (d + 1) (insertFacet f)) =
      Set.range (Fin.cons v (facetList (link L {v}) d f) : Fin (d + 1) → ι) := by
  have h1 : ∀ {n : ℕ} {M : PreAbstractSimplicialComplex ι} (f : Facets M n),
      Set.range (facetList M n f) = f.1 := fun f => by
    rw [← image_facetList f]
    simp
  rw [Fin.range_cons, h1, h1]
  exact Finset.coe_insert v f.1

variable [Fintype ι]

/-- **The degree map of the link.** For a polynomial `q` without the variable `x_v`,
`deg_L(x_v q) = Θ_{0,v}⁻¹ deg_{lk v}(q)`. -/
theorem degreeMap_X_mul [CharP F 2] (hd : d ≠ 0) (hv : Θ 0 v ≠ 0)
    (hΘ : ∀ g : Fin (d + 1) → ι, Function.Injective g → (facetMatrix Θ g).det ≠ 0)
    (ht : ∀ g : Fin (d + 1) → ι, Function.Injective g → ∀ a, facetPoint Θ t g (g a) ≠ 0)
    {q : MvPolynomial ι F} (hq : ∀ x c, eval (Function.update x v c) q = eval x q) :
    degreeMap Θ t (facetList L (d + 1)) (X v * q) = (Θ 0 v)⁻¹ *
      degreeMap (elimMatrix Θ v) (elimVector Θ t v) (facetList (link L {v}) d) q := by
  rw [degreeMap_apply, degreeMap_apply, Finset.mul_sum]
  refine (Finset.sum_of_injOn insertFacet ?_ (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    ?_ ?_).symm
  · intro f _ f' _ h
    have h1 : insert v f.1 = insert v f'.1 := congrArg Subtype.val h
    refine Subtype.ext ?_
    rw [← Finset.erase_insert (notMem_of_facets_link f), h1,
      Finset.erase_insert (notMem_of_facets_link f')]
  · intro f _ hf
    have hvf : v ∉ f.1 := by
      intro hvf
      have hc : (f.1.erase v).card = d := by
        rw [Finset.card_erase_of_mem hvf, f.2.2, Nat.add_sub_cancel]
      have hne : (f.1.erase v).Nonempty := Finset.card_pos.mp (by omega)
      refine hf ⟨⟨f.1.erase v, mem_link.mpr ⟨?_, ?_, ?_⟩, hc⟩, Finset.mem_coe.mpr
        (Finset.mem_univ _), Subtype.ext (Finset.insert_erase hvf)⟩
      · exact (mem_augFaces_of_nonempty hne).mp (augFaces_down _ (.inr f.2.1) _
          (Finset.erase_subset _ _))
      · exact Finset.disjoint_singleton_right.mpr (Finset.notMem_erase v _)
      · rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hvf]
        exact f.2.1
    rw [map_mul, eval_X, facetPoint_of_notMem fun a ha => hvf ?_, zero_mul, mul_zero]
    rw [← ha, ← image_facetList f]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
  · intro f _
    have hg := injective_cons_facetList f
    have hr := range_facetList_insertFacet f
    have hg' := facetList_injective (insertFacet f)
    have h1 := ht _ hg 0
    rw [Fin.cons_zero] at h1
    rw [facetWeight_eq_of_range_eq hg' hg (hΘ _ hg') (hΘ _ hg) hr,
      facetPoint_eq_of_range_eq hg' hg (hΘ _ hg') (hΘ _ hg) hr, map_mul, eval_X,
      facetPoint_elimMatrix hv hg (hΘ _ hg), hq, ← mul_assoc, ← mul_assoc,
      facetWeight_cons hv hg (hΘ _ hg) h1]

/-- The facets of the link of `v`, the linear forms after the elimination and the values after the
elimination satisfy the assumptions for the degree map. -/
theorem isFacetSystem_elimMatrix {k : Type*} [Field k] {e : ℕ}
    {Θ : Matrix (Fin (e + 1 + 1)) ι F} {t : Fin (e + 1 + 1) → F}
    (hlk : IsGorensteinStar k (link L {v}) e) (hv : Θ 0 v ≠ 0)
    (hΘ : ∀ g : Fin (e + 1 + 1) → ι, Function.Injective g → (facetMatrix Θ g).det ≠ 0)
    (ht : ∀ g : Fin (e + 1 + 1) → ι, Function.Injective g → ∀ a, facetPoint Θ t g (g a) ≠ 0) :
    IsFacetSystem (link L {v}) (elimMatrix Θ v) (elimVector Θ t v)
      (facetList (link L {v}) (e + 1)) where
  injective := (isFacetSystem_genericMatrix hlk).injective
  image_injective := (isFacetSystem_genericMatrix hlk).image_injective
  mem_augFaces_iff := (isFacetSystem_genericMatrix hlk).mem_augFaces_iff
  card_filter := (isFacetSystem_genericMatrix hlk).card_filter
  det_ne_zero f := by
    have := hΘ _ (injective_cons_facetList f)
    rw [det_facetMatrix_cons hv] at this
    exact (mul_ne_zero_iff.mp this).2
  facetPoint_ne_zero f a := by
    have hg := injective_cons_facetList f
    have h1 : facetList (link L {v}) (e + 1) f a ≠ v := fun h => by
      have := hg (a₁ := a.succ) (a₂ := 0) (by simpa using h)
      exact Fin.succ_ne_zero a this
    rw [facetPoint_elimMatrix hv hg (hΘ _ hg), Function.update_of_ne h1]
    exact ht _ hg a.succ

end Link

/-! ### The substitution -/

section Hom

variable [DecidableEq ι] [Fintype ι] (Θ : Matrix (Fin (d + 1)) ι F) (v : ι)

/-- The substitution `x_v ↦ - ∑_{u ≠ v} (Θ_{0,u} / Θ_{0,v}) x_u` that eliminates `x_v`. -/
noncomputable def elimHom : MvPolynomial ι F →ₐ[F] MvPolynomial ι F :=
  aeval fun w => if w = v then -∑ u ∈ Finset.univ.erase v, C (Θ 0 u / Θ 0 v) * X u else X w

/-- The substitution `x_v ↦ 0`. -/
noncomputable def dropHom : MvPolynomial ι F →ₐ[F] MvPolynomial ι F :=
  aeval fun w => if w = v then 0 else X w

variable {Θ v}

omit [DecidableEq ι] in
theorem toMvPolynomial_eq_sum {n : ℕ} (Θ : Matrix (Fin n) ι F) (i : Fin n) :
    Θ.toMvPolynomial i = ∑ u, C (Θ i u) * X u := by
  rw [Matrix.toMvPolynomial]
  exact Finset.sum_congr rfl fun u _ => by rw [C_mul_X_eq_monomial]

theorem isHomogeneous_elimHom {p : MvPolynomial ι F} {i : ℕ} (hp : p.IsHomogeneous i) :
    (elimHom Θ v p).IsHomogeneous i := by
  have := hp.aeval (S := F) (n := 1)
    (fun w => if w = v then -∑ u ∈ Finset.univ.erase v, C (Θ 0 u / Θ 0 v) * X u else X w)
    fun w => by
      split_ifs
      · exact (IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _).neg
      · exact isHomogeneous_X F w
  rwa [one_mul] at this

theorem eval_update_elimHom (p : MvPolynomial ι F) (x : ι → F) (c : F) :
    eval (Function.update x v c) (elimHom Θ v p) = eval x (elimHom Θ v p) := by
  rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  change ((aeval (Function.update x v c)).comp (elimHom Θ v)) p =
    ((aeval x).comp (elimHom Θ v)) p
  refine congrArg (fun f : MvPolynomial ι F →ₐ[F] F => f p) (algHom_ext fun w => ?_)
  rw [AlgHom.comp_apply, AlgHom.comp_apply, elimHom, aeval_X]
  split_ifs with hw
  · rw [map_neg, map_neg, map_sum, map_sum]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun u hu => ?_)
    rw [map_mul, map_mul, aeval_X, aeval_X, Function.update_of_ne (Finset.ne_of_mem_erase hu),
      algHom_C, algHom_C]
  · rw [aeval_X, aeval_X, Function.update_of_ne hw]

theorem sub_elimHom_mem (hv : Θ 0 v ≠ 0) (p : MvPolynomial ι F) :
    p - elimHom Θ v p ∈ formIdeal Θ := by
  rw [← Ideal.Quotient.eq]
  change (Ideal.Quotient.mkₐ F (formIdeal Θ)) p =
    ((Ideal.Quotient.mkₐ F (formIdeal Θ)).comp (elimHom Θ v)) p
  refine congrArg (fun f : MvPolynomial ι F →ₐ[F] _ => f p) (algHom_ext fun w => ?_)
  rw [AlgHom.comp_apply, elimHom, aeval_X]
  split_ifs with hw
  · subst hw
    refine Ideal.Quotient.eq.mpr ?_
    have h1 : X w - -∑ u ∈ Finset.univ.erase w, C (Θ 0 u / Θ 0 w) * X u =
        C (Θ 0 w)⁻¹ * Θ.toMvPolynomial 0 := by
      rw [sub_neg_eq_add, toMvPolynomial_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ w),
        mul_add, Finset.mul_sum, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hv, C_1, one_mul]
      refine congrArg _ (Finset.sum_congr rfl fun u _ => ?_)
      rw [← mul_assoc, ← C_mul, div_eq_inv_mul]
    rw [h1]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
  · rfl

theorem dropHom_elimHom (p : MvPolynomial ι F) : dropHom v (elimHom Θ v p) = elimHom Θ v p := by
  change ((dropHom v).comp (elimHom Θ v)) p = _
  refine congrArg (fun f : MvPolynomial ι F →ₐ[F] _ => f p) (algHom_ext fun w => ?_)
  rw [AlgHom.comp_apply, elimHom, aeval_X]
  split_ifs with hw
  · rw [map_neg, map_sum]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun u hu => ?_)
    rw [map_mul, algHom_C, dropHom, aeval_X, ite_eq_right (Finset.ne_of_mem_erase hu)]
    rfl
  · rw [dropHom, aeval_X, ite_eq_right hw]

omit [Fintype ι] in
theorem dropHom_monomial_of_notMem {m : ι →₀ ℕ} (hm : v ∉ m.support) (c : F) :
    dropHom v (monomial m c) = monomial m c := by
  rw [dropHom, aeval_monomial, monomial_eq (s := m)]
  refine congrArg _ (Finsupp.prod_congr fun w hw => ?_)
  rw [ite_eq_right fun h : w = v => hm (h ▸ hw)]

omit [Fintype ι] in
theorem dropHom_monomial_of_mem {m : ι →₀ ℕ} (hm : v ∈ m.support) (c : F) :
    dropHom v (monomial m c) = 0 := by
  rw [dropHom, aeval_monomial, Finsupp.prod, Finset.prod_eq_zero hm, mul_zero]
  rw [ite_eq_left rfl, zero_pow (Finsupp.mem_support_iff.mp hm)]

/-- If the class of `p` after the elimination is zero in the reduction of the face ring of the link
of `v`, then the class of `p` is zero in the reduction of the face ring of the star of `v`. -/
theorem mem_of_reduction_elimHom_eq_zero {L : PreAbstractSimplicialComplex ι} (hvL : {v} ∈ L)
    (hv : Θ 0 v ≠ 0) {p : MvPolynomial ι F}
    (h : reduction (link L {v}) (elimMatrix Θ v) (elimHom Θ v p) = 0) :
    p ∈ starIdeal F L {v} ⊔ formIdeal Θ := by
  have h1 : starIdeal F (link L {v}) ∅ ⊔ formIdeal (elimMatrix Θ v) ≤
      (starIdeal F L {v} ⊔ formIdeal Θ).comap (dropHom v) := by
    refine sup_le (fun q hq => ?_) (Ideal.span_le.mpr ?_)
    · rw [Ideal.mem_comap, q.as_sum, map_sum]
      refine Ideal.sum_mem _ fun m hm => ?_
      by_cases hvm : v ∈ m.support
      · rw [dropHom_monomial_of_mem hvm]
        exact zero_mem _
      · rw [dropHom_monomial_of_notMem hvm]
        refine Ideal.mem_sup_left (mem_starIdeal_iff.mpr fun m' hm' => ?_)
        rw [coeff_monomial, ite_eq_right_iff]
        rintro rfl
        refine absurd (mem_starIdeal_iff.mp hq m ?_) (mem_support_iff.mp hm)
        rw [Finset.union_empty]
        exact (mem_augFaces_link (.inr hvL)).mpr ⟨Finset.disjoint_singleton_right.mpr hvm, hm'⟩
    · rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap]
      have h2 : dropHom v ((elimMatrix Θ v).toMvPolynomial i) =
          Θ.toMvPolynomial i.succ - C (Θ i.succ v / Θ 0 v) * Θ.toMvPolynomial 0 := by
        rw [toMvPolynomial_eq_sum, toMvPolynomial_eq_sum, toMvPolynomial_eq_sum, map_sum,
          Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [map_mul, algHom_C, dropHom, aeval_X]
        by_cases hu : u = v
        · subst hu
          rw [ite_eq_left rfl, mul_zero, ← mul_assoc, ← C_mul, div_mul_cancel₀ _ hv, sub_self]
        · rw [ite_eq_right hu, elimMatrix, algebraMap_eq, C_sub, C_mul]
          ring
      rw [h2]
      exact Ideal.mem_sup_right (sub_mem (Ideal.subset_span ⟨_, rfl⟩)
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)))
  have h3 := h1 ((reduction_eq_zero_iff_mem _).mp h)
  rw [Ideal.mem_comap, dropHom_elimHom] at h3
  have h4 := add_mem (le_sup_right (a := starIdeal F L {v}) (sub_elimHom_mem hv p)) h3
  rwa [sub_add_cancel] at h4

end Hom

end TopComb.ManifoldFaceNumbers
