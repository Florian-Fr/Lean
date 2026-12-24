module

public import TopComb.SerreSecondPage.CellValues

/-!
# The first two pages of the spectral sequence of the Borel pair

Let `(X, A)` be a pair of a `G`-space and an invariant subset, for a discrete group `G`, and let `k`
be a commutative ring. We consider the spectral sequence of the Borel pair `(X_G, A_G)` over `BG`
given by the skeleta of Milnor's classifying space, `TopComb.SerrePages.borelTower A k`.

* `TopComb.exists_firstPageEquiv`: `E₁^{p,q}` is the module of the `G`-equivariant functions on the
  `p`-simplices of `EG` with values in `H^q(X, A; k)`, and `d₁` is the alternating sum over the
  faces.
* `TopComb.exists_secondPageEquiv`: `E₂^{p,q} ≅ Hᵖ(G; H^q(X, A; k))`, the cohomology of the group
  `G` with coefficients in the representation `TopComb.pairRep A k q`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Set Topology TauCeti HomologicalComplex

namespace TopComb

/-- Two surjective homomorphisms with the same kernel have isomorphic targets. -/
theorem exists_linearEquiv_of_ker_eq {R M N N' : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N'] (φ : M →ₗ[R] N) (ψ : M →ₗ[R] N')
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ) (h : ∀ x, φ x = 0 ↔ ψ x = 0) :
    ∃ e : N ≃ₗ[R] N', ∀ x, e (φ x) = ψ x := by
  have hker : LinearMap.ker φ = LinearMap.ker ψ := Submodule.ext h
  refine ⟨(φ.quotKerEquivOfSurjective hφ).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hker ≪≫ₗ
    ψ.quotKerEquivOfSurjective hψ, fun x ↦ ?_⟩
  have h : (φ.quotKerEquivOfSurjective hφ).symm (φ x) = Submodule.Quotient.mk x :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  change ψ.quotKerEquivOfSurjective hψ (Submodule.quotEquivOfEq _ _ hker
    ((φ.quotKerEquivOfSurjective hφ).symm (φ x))) = _
  rw [h]
  rfl

/-! ### Indexing by the two degrees -/

namespace RestrictionTower

universe v

variable {R : Type*} [Ring R] {L : CochainComplex (ModuleCat.{v} R) ℕ} (T : RestrictionTower L)

/-- `TopComb.RestrictionTower.exists_pageHom` for the terms `E_r^{p,q}` with `p, q ≥ 0`. -/
theorem exists_pageHom_nat (r : ℤ) (hr : 1 ≤ r) :
    ∃ φ : ∀ p q : ℕ, T.pageCochains r p (q + p) →ₗ[R]
        (T.spectralSequence.page r hr).X ((p : ℤ), (q : ℤ)),
      (∀ p q, Function.Surjective (φ p q)) ∧
      (∀ (p q : ℕ) x, φ p q x = 0 ↔ ∃ w : L.X (q + p - 1), (T.res (p - r)).f (q + p - 1) w = 0 ∧
        (T.res p).f (q + p) (x.1 - L.d (q + p - 1) (q + p) w) = 0) ∧
      ∀ (p q : ℕ) x (p' q' : ℕ) (y : T.pageCochains r p' (q' + p')),
        (p' : ℤ) = p + r → q' + p' = q + p + 1 → y.1 = L.d (q + p) (q' + p') x.1 →
        (T.spectralSequence.page r hr).d ((p : ℤ), (q : ℤ)) ((p' : ℤ), (q' : ℤ)) (φ p q x) =
          φ p' q' y := by
  obtain ⟨φ, h₁, h₂, h₃⟩ := T.exists_pageHom r hr
  have hi (p n : ℤ) (q : ℕ) (h : n - p = q) : ((p, n - p) : ℤ × ℤ) = (p, (q : ℤ)) := by rw [h]
  let E := T.spectralSequence.page r hr
  let i (p : ℤ) (n q : ℕ) (h : (n : ℤ) - p = q) : E.X (p, (n : ℤ) - p) ≅ E.X (p, (q : ℤ)) :=
    E.XIsoOfEq (hi p n q h)
  have hqp (p q : ℕ) : ((q + p : ℕ) : ℤ) - p = q := by push_cast; ring
  have hinj (p : ℤ) (n q : ℕ) (h : (n : ℤ) - p = q) : Function.Injective (i p n q h).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  refine ⟨fun p q ↦ (i p (q + p) q (hqp p q)).hom.hom ∘ₗ φ p (q + p), fun p q ↦ ?_,
    fun p q x ↦ ?_, fun p q x p' q' y hp hq hy ↦ ?_⟩
  · exact ((ModuleCat.epi_iff_surjective (i p (q + p) q (hqp p q)).hom).1 inferInstance).comp
      (h₁ p (q + p))
  · refine Iff.trans ?_ (h₂ p (q + p) x)
    exact map_eq_zero_iff (i p (q + p) q (hqp p q)).hom.hom (hinj _ _ _ (hqp p q))
  · -- the general form of the target index
    have key (P : ℤ) (hP : P = p + r) (n : ℕ) (hn : n = q + p + 1) (h : (n : ℤ) - P = q')
        (z : T.pageCochains r P n) (hz : z.1 = L.d (q + p) n x.1) :
        E.d ((p : ℤ), (q : ℤ)) (P, (q' : ℤ)) ((i p (q + p) q (hqp p q)).hom (φ p (q + p) x)) =
          (i P n q' h).hom (φ P n z) := by
      subst hP hn
      obtain rfl : z = ⟨_, T.d_mem_pageCochains x.2⟩ := Subtype.ext hz
      rw [← h₃ p (q + p) x]
      have e₁ := ConcreteCategory.congr_hom
        (E.XIsoOfEq_hom_comp_d (hi p (q + p : ℕ) q (hqp p q)) (p + r, (q' : ℤ))) (φ p (q + p) x)
      have e₂ := ConcreteCategory.congr_hom
        (E.d_comp_XIsoOfEq_hom (hi (p + r) (q + p + 1 : ℕ) q' h) (p, ((q + p : ℕ) : ℤ) - p))
          (φ p (q + p) x)
      exact Eq.trans e₁ e₂.symm
    exact key p' hp (q' + p') hq (hqp p' q') y hy

theorem d_mem_pageCochains_of_eq {r p p' : ℤ} {n n' : ℕ} {x : L.X n} (hx : x ∈ T.pageCochains r p n)
    (hp : p' = p + r) (hn : n' = n + 1) : L.d n n' x ∈ T.pageCochains r p' n' := by
  subst hp hn
  exact T.d_mem_pageCochains hx

/-- Families of surjective homomorphisms from the relative cochains with the kernels of the
homomorphisms onto the first page identify the first page with its differential. -/
theorem exists_firstPageEquiv_of_values {N : ℕ → ℕ → Type*} [∀ p q, AddCommGroup (N p q)]
    [∀ p q, Module R (N p q)] (ψ : ∀ p q : ℕ, T.pageCochains 1 p (q + p) →ₗ[R] N p q)
    (δ : ∀ p q : ℕ, N p q →ₗ[R] N (p + 1) q) (hψ : ∀ p q, Function.Surjective (ψ p q))
    (hker : ∀ (p q : ℕ) x, ψ p q x = 0 ↔ ∃ w : L.X (q + p - 1),
      (T.res (p - 1)).f (q + p - 1) w = 0 ∧
        (T.res p).f (q + p) (x.1 - L.d (q + p - 1) (q + p) w) = 0)
    (hd : ∀ (p q : ℕ) x (y : T.pageCochains 1 (p + 1 : ℕ) (q + (p + 1))),
      y.1 = L.d (q + p) (q + (p + 1)) x.1 → ψ (p + 1) q y = δ p q (ψ p q x)) :
    ∃ (φ : ∀ p q : ℕ, T.pageCochains 1 p (q + p) →ₗ[R]
        (T.spectralSequence.page 1).X ((p : ℤ), (q : ℤ)))
      (e : ∀ p q : ℕ, (T.spectralSequence.page 1).X ((p : ℤ), (q : ℤ)) ≃ₗ[R] N p q),
      (∀ p q, Function.Surjective (φ p q)) ∧ (∀ p q x, e p q (φ p q x) = ψ p q x) ∧
      ∀ p q u, e (p + 1) q ((T.spectralSequence.page 1).d
          ((p : ℤ), (q : ℤ)) (((p + 1 : ℕ) : ℤ), (q : ℤ)) u) = δ p q (e p q u) := by
  obtain ⟨φ, h₁, h₂, h₃⟩ := T.exists_pageHom_nat 1 le_rfl
  have H (p q : ℕ) := exists_linearEquiv_of_ker_eq (φ p q) (ψ p q) (h₁ p q) (hψ p q)
    fun x ↦ (h₂ p q x).trans (hker p q x).symm
  have he (p q x) : (H p q).choose (φ p q x) = ψ p q x := (H p q).choose_spec x
  refine ⟨φ, fun p q ↦ (H p q).choose, h₁, he, fun p q u ↦ ?_⟩
  obtain ⟨x, rfl⟩ := h₁ p q u
  have hy : L.d (q + p) (q + (p + 1)) x.1 ∈ T.pageCochains 1 (p + 1 : ℕ) (q + (p + 1)) :=
    T.d_mem_pageCochains_of_eq x.2 (Nat.cast_succ p) rfl
  rw [h₃ p q x (p + 1) q ⟨_, hy⟩ (Nat.cast_succ p) rfl rfl, he, he]
  exact hd p q x ⟨_, hy⟩ rfl

end RestrictionTower

attribute [local instance] universalGSpaceVertexOrder

variable {G : Type} [Group G] {X : Type} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] (A : SubMulAction G X) (k : Type) [CommRing k]

/-! ### The first page -/

/-- The values on the simplices of the relative cochains `x` of degree `q + p` that vanish over the
`(p - 1)`-skeleton and whose coboundary vanishes over the `p`-skeleton. -/
def firstPageValue (p q : ℕ) : (SerrePages.borelTower A k).pageCochains 1 p (q + p) →ₗ[k]
    equivariantCochains (pairRep A k q) p where
  toFun x := cellValue p q x.1 x.2.1 (res_congr (add_sub_cancel_right _ _) x.2.2)
  map_add' _ _ := cellValue_add ..
  map_smul' _ _ := cellValue_smul ..

variable {A k}

theorem firstPageValue_apply (p q : ℕ)
    (x : (SerrePages.borelTower A k).pageCochains 1 p (q + p)) : firstPageValue A k p q x =
      cellValue p q x.1 x.2.1 (res_congr (add_sub_cancel_right _ _) x.2.2) := rfl

theorem surjective_firstPageValue (p q : ℕ) : Function.Surjective (firstPageValue A k p q) := by
  intro f
  obtain ⟨x, hx, hdx, h⟩ := exists_cellValue_eq p q f
  exact ⟨⟨x, hx, res_congr (add_sub_cancel_right _ _).symm hdx⟩, h⟩

theorem firstPageValue_eq_zero_iff (p q : ℕ)
    (x : (SerrePages.borelTower A k).pageCochains 1 p (q + p)) : firstPageValue A k p q x = 0 ↔
      ∃ w : (borelCochains A k).X (q + p - 1),
        ((SerrePages.borelTower A k).res (p - 1)).f (q + p - 1) w = 0 ∧
          ((SerrePages.borelTower A k).res p).f (q + p)
            (x.1 - (borelCochains A k).d (q + p - 1) (q + p) w) = 0 :=
  cellValue_eq_zero_iff p q x.1 _ _

variable (A k) in
/-- **The first page.** `E₁^{p,q}` is isomorphic to the module of the `G`-equivariant functions on
the `p`-simplices of Milnor's space `EG` with values in `H^q(X, A; k)`, and `d₁` corresponds to the
coboundary, the alternating sum over the faces. The isomorphism maps the element given by a relative
cochain `x` to the function of the values of `x` on the simplices. -/
theorem exists_firstPageEquiv :
    ∃ (φ : ∀ p q : ℕ, (SerrePages.borelTower A k).pageCochains 1 p (q + p) →ₗ[k]
        ((SerrePages.borelTower A k).spectralSequence.page 1).X ((p : ℤ), (q : ℤ)))
      (e : ∀ p q : ℕ, ((SerrePages.borelTower A k).spectralSequence.page 1).X ((p : ℤ), (q : ℤ))
        ≃ₗ[k] equivariantCochains (pairRep A k q) p),
      (∀ p q, Function.Surjective (φ p q)) ∧
      (∀ p q x, e p q (φ p q x) = firstPageValue A k p q x) ∧
      ∀ p q u, e (p + 1) q (((SerrePages.borelTower A k).spectralSequence.page 1).d
          ((p : ℤ), (q : ℤ)) (((p + 1 : ℕ) : ℤ), (q : ℤ)) u) =
        equivariantCoboundary (pairRep A k q) p (e p q u) := by
  refine (SerrePages.borelTower A k).exists_firstPageEquiv_of_values (firstPageValue A k)
    (fun p q ↦ equivariantCoboundary (pairRep A k q) p) surjective_firstPageValue
    firstPageValue_eq_zero_iff ?_
  rintro p q x ⟨y, hy⟩ rfl
  exact cellValue_d p q x.1 _ _ _ _

/-! ### The second page -/

omit [ContinuousConstSMul G X] in
theorem mem_pageCochains_one {p : ℤ} {n : ℕ} {x : (borelCochains A k).X n}
    (hx : x ∈ (SerrePages.borelTower A k).pageCochains 2 p n) :
    x ∈ (SerrePages.borelTower A k).pageCochains 1 p n :=
  ⟨hx.1, (SerrePages.borelTower A k).res_eq_zero_of_le (by lia) _ hx.2⟩

/-- The values of the relative cochains whose coboundary vanishes over the `(p + 1)`-skeleton are
cocycles. -/
theorem equivariantCoboundary_firstPageValue (p q : ℕ)
    (x : (SerrePages.borelTower A k).pageCochains 1 p (q + p))
    (hx : ((SerrePages.borelTower A k).res (p + 1 : ℕ)).f (q + p + 1)
      ((borelCochains A k).d (q + p) (q + p + 1) x.1) = 0) :
    equivariantCoboundary (pairRep A k q) p (firstPageValue A k p q x) = 0 := by
  have h₀ : (borelCochains A k).d (q + p + 1) (q + p + 1 + 1)
      ((borelCochains A k).d (q + p) (q + p + 1) x.1) = 0 :=
    ConcreteCategory.congr_hom ((borelCochains A k).d_comp_d _ _ _) x.1
  exact (cellValue_d p q x.1 _ _ (res_sub_one_eq_zero hx) (by
    refine (congrArg _ h₀).trans (map_zero _))).symm.trans (cellValue_eq_zero_of_res _ _ _ _ _ hx)

theorem d_firstPageValue_eq_zero (p q : ℕ)
    (x : (SerrePages.borelTower A k).pageCochains 2 p (q + p)) :
    (equivariantCochainComplex (pairRep A k q)).d p (p + 1)
      (firstPageValue A k p q ⟨x.1, mem_pageCochains_one x.2⟩) = 0 := by
  rw [equivariantCochainComplex_d]
  exact equivariantCoboundary_firstPageValue p q _
    (res_congr (by push_cast; ring) x.2.2)

variable (A k) in
/-- The class in the cohomology of the equivariant cochains of the values of a relative cochain
`x` of degree `q + p` that vanishes over the `(p - 1)`-skeleton and whose coboundary vanishes over
the `(p + 1)`-skeleton. -/
def secondPageValue (p q : ℕ) : (SerrePages.borelTower A k).pageCochains 2 p (q + p) →ₗ[k]
    (equivariantCochainComplex (pairRep A k q)).homology p where
  toFun x := kerClass (K := equivariantCochainComplex (pairRep A k q))
    (firstPageValue A k p q ⟨x.1, mem_pageCochains_one x.2⟩) (d_firstPageValue_eq_zero p q x)
  map_add' x y := (kerClass_congr (map_add (firstPageValue A k p q)
    ⟨x.1, mem_pageCochains_one x.2⟩ ⟨y.1, mem_pageCochains_one y.2⟩) _).trans (kerClass_add _ _ _)
  map_smul' r x := (kerClass_congr (map_smul (firstPageValue A k p q) r
    ⟨x.1, mem_pageCochains_one x.2⟩) _).trans (kerClass_smul r _ _)

theorem secondPageValue_apply (p q : ℕ)
    (x : (SerrePages.borelTower A k).pageCochains 2 p (q + p)) : secondPageValue A k p q x =
      kerClass (K := equivariantCochainComplex (pairRep A k q))
        (firstPageValue A k p q ⟨x.1, mem_pageCochains_one x.2⟩) (d_firstPageValue_eq_zero p q x) :=
  rfl

theorem surjective_secondPageValue (p q : ℕ) : Function.Surjective (secondPageValue A k p q) := by
  intro c
  obtain ⟨f, hf, rfl⟩ := exists_kerClass c
  obtain ⟨x, hx, hdx, rfl⟩ := exists_cellValue_eq p q f
  rw [equivariantCochainComplex_d] at hf
  have h₀ : (borelCochains A k).d (q + p + 1) (q + p + 1 + 1)
      ((borelCochains A k).d (q + p) (q + p + 1) x) = 0 :=
    ConcreteCategory.congr_hom ((borelCochains A k).d_comp_d _ _ _) x
  have hx' : ((SerrePages.borelTower A k).res ((p + 1 : ℕ) - 1)).f (q + p + 1)
      ((borelCochains A k).d (q + p) (q + p + 1) x) = 0 := res_congr (by push_cast; ring) hdx
  obtain ⟨(w : (borelCochains A k).X (q + p)), hw, hdw⟩ :=
    (cellValue_eq_zero_iff (p + 1) q _ hx' (by exact (congrArg _ h₀).trans (map_zero _))).1
      ((cellValue_d p q x hx hdx hx' _).trans hf)
  have hw' : ((SerrePages.borelTower A k).res p).f (q + p) w = 0 :=
    res_congr (by push_cast; ring) hw
  have hd : ((SerrePages.borelTower A k).res (p + 1 : ℕ)).f (q + p + 1)
      ((borelCochains A k).d (q + p) (q + p + 1) (x - w)) = 0 := by
    rw [map_sub ((borelCochains A k).d (q + p) (q + p + 1)).hom]
    exact hdw
  have hxw : x - w ∈ (SerrePages.borelTower A k).pageCochains 2 p (q + p) :=
    ⟨(map_sub _ _ _).trans ((congrArg₂ (· - ·) hx (res_sub_one_eq_zero hw')).trans
      (sub_zero 0)),
      res_congr (by push_cast; ring) hd⟩
  refine ⟨⟨x - w, hxw⟩, kerClass_congr (K := equivariantCochainComplex (pairRep A k q)) ?_ _⟩
  refine cellValue_congr p q _ _ _ _ _ _ ?_
  rw [sub_sub_cancel_left, map_neg, hw', neg_zero]

theorem secondPageValue_eq_zero_iff (p q : ℕ)
    (x : (SerrePages.borelTower A k).pageCochains 2 p (q + p)) : secondPageValue A k p q x = 0 ↔
      ∃ w : (borelCochains A k).X (q + p - 1),
        ((SerrePages.borelTower A k).res (p - 2)).f (q + p - 1) w = 0 ∧
          ((SerrePages.borelTower A k).res p).f (q + p)
            (x.1 - (borelCochains A k).d (q + p - 1) (q + p) w) = 0 := by
  refine (kerClass_eq_zero_iff _ _).trans ?_
  rcases p with _ | p
  · have hd : (equivariantCochainComplex (pairRep A k q)).d (0 - 1) 0 = 0 :=
      (equivariantCochainComplex (pairRep A k q)).shape _ _ (by simp)
    have h₁ : (∃ w, (equivariantCochainComplex (pairRep A k q)).d (0 - 1) 0 w =
        firstPageValue A k 0 q ⟨x.1, mem_pageCochains_one x.2⟩) ↔
          firstPageValue A k 0 q ⟨x.1, mem_pageCochains_one x.2⟩ = 0 := by
      rw [hd]
      exact ⟨fun ⟨_, hw⟩ ↦ hw.symm, fun h ↦ ⟨0, h.symm⟩⟩
    refine h₁.trans ((firstPageValue_eq_zero_iff _ _ _).trans (exists_congr fun w ↦
      and_congr_left fun _ ↦ ?_))
    have hz (a : ℤ) (ha : a ≤ -1) := (SerrePages.borelTower A k).res_eq_zero_of_neg
      (SerrePages.isZero_borelTower A) ha w
    exact iff_of_true (hz _ (by simp)) (hz _ (by simp))
  · have hw₁ {w : (borelCochains A k).X (q + p)}
        (hw : ((SerrePages.borelTower A k).res ((p + 1 : ℕ) - 2)).f (q + p) w = 0)
        (hxw : ((SerrePages.borelTower A k).res (p + 1 : ℕ)).f (q + p + 1)
          (x.1 - (borelCochains A k).d (q + p) (q + p + 1) w) = 0) :
        w ∈ (SerrePages.borelTower A k).pageCochains 1 p (q + p) := by
      refine ⟨res_congr (by push_cast; ring) hw, res_congr (a := ((p + 1 : ℕ) : ℤ) - 1)
        (by push_cast; ring) ?_⟩
      have h := res_sub_one_eq_zero hxw
      exact neg_eq_zero.1 ((zero_sub _).symm.trans
        ((congrArg (· - _) x.2.1.symm).trans ((map_sub _ _ _).symm.trans h)))
    -- the coboundary of an element of the first page
    let y (w : (borelCochains A k).X (q + p))
        (hw : w ∈ (SerrePages.borelTower A k).pageCochains 1 p (q + p)) :
        (SerrePages.borelTower A k).pageCochains 1 (p + 1 : ℕ) (q + (p + 1)) :=
      ⟨(borelCochains A k).d (q + p) (q + (p + 1)) w,
        (SerrePages.borelTower A k).d_mem_pageCochains_of_eq hw (Nat.cast_succ p) rfl⟩
    have hy (w) (hw) : firstPageValue A k (p + 1) q (y w hw) = equivariantCoboundary
        (pairRep A k q) p (firstPageValue A k p q ⟨w, hw⟩) := cellValue_d p q w _ _ _ _
    have hC (g : equivariantCochains (pairRep A k q) p) :
        (equivariantCochainComplex (pairRep A k q)).d p (p + 1) g =
          equivariantCoboundary (pairRep A k q) p g :=
      ConcreteCategory.congr_hom (equivariantCochainComplex_d _ p) g
    constructor
    · rintro ⟨g, hg⟩
      obtain ⟨⟨w, hw⟩, rfl⟩ := surjective_firstPageValue p q g
      have h := (hy w hw).trans ((hC _).symm.trans hg)
      obtain ⟨(w' : (borelCochains A k).X (q + p)), hw', hd⟩ :=
        (firstPageValue_eq_zero_iff (p + 1) q (⟨x.1, mem_pageCochains_one x.2⟩ - y w hw)).1
          (by rw [map_sub, h, sub_self])
      have e₁ : ((SerrePages.borelTower A k).res (p - 1)).f (q + p) w' = 0 :=
        res_congr (by push_cast; ring) (res_sub_one_eq_zero hw')
      have e₂ : ((SerrePages.borelTower A k).res (p - 1)).f (q + p) (w + w') = 0 := by
        rw [map_add, hw.1, e₁, add_zero]
      refine ⟨w + w', res_congr (by push_cast; ring) e₂, Eq.trans (congrArg _ ?_) hd⟩
      refine (congrArg (x.1 - ·) (map_add ((borelCochains A k).d (q + p) (q + (p + 1))).hom
        w w')).trans ?_
      exact (sub_sub _ _ _).symm
    · rintro ⟨w, hw, hxw⟩
      refine ⟨firstPageValue A k p q ⟨w, hw₁ hw hxw⟩, ?_⟩
      refine (hC _).trans ((hy w (hw₁ hw hxw)).symm.trans ?_)
      exact (cellValue_congr (p + 1) q _ _ _ _ _ _ hxw).symm

variable (A k) in
/-- **The second page.** `E₂^{p,q}` is isomorphic to `Hᵖ(G; H^q(X, A; k))`, the cohomology of the
group `G` with coefficients in the representation of `G` on `H^q(X, A; k)`. The isomorphism maps the
element given by a relative cochain `x` to the class of the cocycle of the values of `x` on the
simplices of Milnor's space `EG`. -/
theorem exists_secondPageEquiv :
    ∃ (φ : ∀ p q : ℕ, (SerrePages.borelTower A k).pageCochains 2 p (q + p) →ₗ[k]
        ((SerrePages.borelTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)))
      (e : ∀ p q : ℕ, ((SerrePages.borelTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ))
        ≃ₗ[k] groupCohomology (pairRep A k q) p),
      (∀ p q, Function.Surjective (φ p q)) ∧
      ∀ p q x, e p q (φ p q x) =
        (equivariantCohomologyIso (pairRep A k q) p).hom (secondPageValue A k p q x) := by
  obtain ⟨φ, h₁, h₂, -⟩ := (SerrePages.borelTower A k).exists_pageHom_nat 2 one_le_two
  have H (p q : ℕ) := exists_linearEquiv_of_ker_eq (φ p q) (secondPageValue A k p q)
    (h₁ p q) (surjective_secondPageValue p q) fun x ↦
      (h₂ p q x).trans (secondPageValue_eq_zero_iff p q x).symm
  exact ⟨φ, fun p q ↦ (H p q).choose ≪≫ₗ
    (equivariantCohomologyIso (pairRep A k q) p).toLinearEquiv, h₁, fun p q x ↦
      congrArg (equivariantCohomologyIso (pairRep A k q) p).hom ((H p q).choose_spec x)⟩

variable (A k) in
/-- `E₂^{p,q} ≅ Hᵖ(G; H^q(X, A; k))` for fixed degrees. -/
theorem nonempty_secondPageEquiv (p q : ℕ) :
    Nonempty (((SerrePages.borelTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)) ≃ₗ[k]
      groupCohomology (pairRep A k q) p) := by
  obtain ⟨-, e, -⟩ := exists_secondPageEquiv A k
  exact ⟨e p q⟩

end TopComb
