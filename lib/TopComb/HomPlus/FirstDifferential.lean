module

public import TopComb.HomPlus.Filtration

/-!
# The first differential of the filtration by the support

The page `E₁` of the filtration of the cochains of `Hom₊(T, G)` by the support is
`E₁^{p,q} ≅ ∏_S H^q(Hom(T[S], G))`, the product over the sets `S ⊆ V(T)` with `p + 1` elements
(`JoinComplex.firstPageEquiv`). This file computes `d₁ : E₁^{p,q} → E₁^{p+1,q}` in these terms: for
a set `S` with `p + 2` elements

`d₁(ξ)_S = ∑_{v ∈ S} (-1)^{|{u ∈ S | u < v}| + p + q + 1} i_v^*(ξ_{S ∖ v})`,

where `i_v^*` is induced by the restriction map `Hom(T[S], G) → Hom(T[S ∖ v], G)`
(`JoinComplex.firstPageEquiv_d`). For coefficients of characteristic `2` the signs disappear
(`JoinComplex.firstPageEquiv_d_of_charTwo`).

* `JoinComplex.suppComap`: the map of cochain complexes `C^*(Hom(T[S], G)) → C^*(Hom(T[S'], G))` for
  `S ⊆ S'`.
* `JoinComplex.entryMap_coboundary`: the formula for cochains.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsection 20.2.1, p. 356.
-/

@[expose] public section

noncomputable section

open Finset CategoryTheory

namespace TopComb.JoinComplex

universe u

/-! ### Signs -/

section Signs

variable {A B W : Type u} [Fintype A] [LinearOrder A] [Fintype B] [LinearOrder B]

/-- The numbers `c(η)` for a function `η` on a linearly ordered set `A` and for its restriction to
the complement of an element `v`, up to the parity. -/
theorem even_evenCard_add {g : B → A} (hg : StrictMono g) {v : A}
    (hr : ∀ u, u ∈ Set.range g ↔ u ≠ v) (η : A → Finset W) (h₁ : #(η v) = 1) :
    Even (evenCard η + ∑ u with u < v, #(η u) + #{u | u < v} + evenCard (η ∘ g) + size η + 1) := by
  have hv : univ.image g = univ.erase v := by
    ext u
    simpa using hr u
  have hpos : ∀ u : B, #{t | t < u} = #{t ∈ univ.erase v | t < g u} := by
    intro u
    rw [← hv, filter_image, card_image_of_injective _ hg.injective]
    simp only [hg.lt_iff_lt]
  have hB : evenCard (η ∘ g) = ∑ u ∈ univ.erase v,
      if Even (#{t ∈ univ.erase v | t < u} + 1) then #(η u) else 0 := by
    rw [evenCard, sum_filter, ← hv, sum_image hg.injective.injOn, hv]
    exact sum_congr rfl fun u _ => by rw [hpos]; rfl
  have hA : evenCard η = (if Even (#{u | u < v} + 1) then 1 else 0) +
      ∑ u ∈ univ.erase v, if Even (#{t | t < u} + 1) then #(η u) else 0 := by
    rw [evenCard, sum_filter, ← add_sum_erase _ _ (mem_univ v), h₁]
  have hl : ∑ u with u < v, #(η u) = ∑ u ∈ univ.erase v, if u < v then #(η u) else 0 := by
    rw [sum_filter, ← add_sum_erase _ _ (mem_univ v), ite_eq_right (lt_irrefl v), zero_add]
  have hs : size η = 1 + ∑ u ∈ univ.erase v, #(η u) := by
    rw [size, ← add_sum_erase _ _ (mem_univ v), h₁]
  have key : Even (∑ u ∈ univ.erase v, ((if Even (#{t | t < u} + 1) then #(η u) else 0) +
      (if u < v then #(η u) else 0) +
      (if Even (#{t ∈ univ.erase v | t < u} + 1) then #(η u) else 0) + #(η u))) := by
    refine even_sum _ fun u hu => ?_
    have hu' := ne_of_mem_erase hu
    rcases lt_or_gt_of_ne hu' with h | h
    · have hc : #{t ∈ univ.erase v | t < u} = #{t | t < u} := by
        congr 1
        ext t
        simp only [mem_filter, mem_erase, mem_univ, and_true, true_and, and_iff_right_iff_imp]
        rintro ht rfl
        exact lt_asymm ht h
      rw [hc, ite_eq_left h]
      split_ifs
      · exact ⟨2 * #(η u), by ring⟩
      · exact ⟨#(η u), by ring⟩
    · have hc : #{t ∈ univ.erase v | t < u} + 1 = #{t | t < u} := by
        rw [filter_erase]
        exact card_erase_add_one (mem_filter.2 ⟨mem_univ _, h⟩)
      rw [ite_eq_right h.not_gt, ← hc]
      simp only [Nat.even_add_one (n := #{t ∈ univ.erase v | t < u} + 1)]
      split_ifs <;> exact ⟨#(η u), by ring⟩
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib] at key
  rw [hA, hB, hl, hs]
  obtain ⟨k, hk⟩ := key
  split_ifs with h
  · rw [Nat.even_add_one, Nat.not_even_iff] at h
    rw [Nat.even_iff]
    omega
  · rw [Nat.even_add_one, not_not, Nat.even_iff] at h
    rw [Nat.even_iff]
    omega

end Signs

variable {V W : Type u} [Fintype V] [LinearOrder V] [LinearOrder W] {R : Type u} [CommRing R]
  {L : JoinComplex V W} {M : ModuleCat.{u} R} {p q : ℕ}

/-! ### Restriction maps -/

section Comap

variable {S S' : Finset V}

/-- The inclusion of `S` into `S'`. -/
def suppIncl (h : S ⊆ S') : S → S' := fun v => ⟨v.1, h v.2⟩

omit [Fintype V] in
theorem strictMono_suppIncl (h : S ⊆ S') : StrictMono (suppIncl h) := fun _ _ hab => hab

omit [Fintype V] [LinearOrder V] [LinearOrder W] in
theorem comapCell_mem_onSupport (h : S ⊆ S') (η : S' → NonemptyFinset W)
    (hη : η ∈ (L.onSupport S').fullCells) :
    ProductComplex.comapCell (suppIncl h) W η ∈ (L.onSupport S).fullCells := by
  refine L.lower (fun v w hw => ?_) hη
  obtain ⟨hv, hw⟩ := mem_zeroExt.1 hw
  exact mem_zeroExt.2 ⟨h hv, hw⟩

variable (R L M) in
/-- **The restriction maps**: for `S ⊆ S'` the map `C^*(Hom(T[S], G)) → C^*(Hom(T[S'], G))` of
cochain complexes induced by the restriction of cells to `S`. -/
def suppComap (h : S ⊆ S') : suppCochains R L M S ⟶ suppCochains R L M S' :=
  ProductComplex.comapCochain M (suppIncl h) (strictMono_suppIncl h).injective
    (comapCell_mem_onSupport h)

variable (R L M q) in
/-- The restriction maps on the cochains of degree `q`. -/
def suppComapLin (h : S ⊆ S') : ((L.onSupport S).fullCells.Cell q → M) →ₗ[R]
    ((L.onSupport S').fullCells.Cell q → M) := ((suppComap R L M h).f q).hom

omit [Fintype V] in
/-- The value on a cell `η` is the value on the restriction of `η`, or `0` if the dimension of the
restriction is smaller. -/
theorem suppComapLin_apply (h : S ⊆ S') (x : (L.onSupport S).fullCells.Cell q → M)
    (η : (L.onSupport S').fullCells.Cell q) :
    suppComapLin R L M q h x η =
      ProductComplex.cochainValue x (ProductComplex.comapCell (suppIncl h) W η.1) := by
  have hs : ProductComplex.comapSign (suppIncl h) η.1 = 1 := by
    rw [ProductComplex.comapSign, inversions, sum_eq_zero, pow_zero]
    refine fun a _ => sum_eq_zero fun b _ => ite_eq_right fun h' => ?_
    exact lt_asymm h'.1 ((strictMono_suppIncl h).lt_iff_lt.1 h'.2)
  refine (ProductComplex.comapCochain_f_apply _ _ x η).trans ?_
  rw [hs, one_smul]

omit [Fintype V] in
theorem d_suppComapLin (h : S ⊆ S') {x : (L.onSupport S).fullCells.Cell q → M}
    (hx : (suppCochains R L M S).d q (q + 1) x = 0) :
    (suppCochains R L M S').d q (q + 1) (suppComapLin R L M q h x) = 0 := by
  have h₁ := ConcreteCategory.congr_hom ((suppComap R L M h).comm q (q + 1)) x
  have h₂ : (suppComap R L M h).f (q + 1) ((suppCochains R L M S).d q (q + 1) x) = 0 := by
    rw [hx, map_zero]
  exact h₁.trans h₂

end Comap

/-! ### The formula for cochains -/

section Cochains

omit [Fintype V] in
/-- The set `S` without the element `v`. -/
def SuppSets.erase (S : SuppSets V (p + 1)) (v : S.1) : SuppSets V p :=
  ⟨S.1.erase v, by rw [card_erase_of_mem v.2, S.2, Nat.add_sub_cancel]⟩

omit [Fintype V] in
theorem SuppSets.erase_subset (S : SuppSets V (p + 1)) (v : S.1) : (S.erase v).1 ⊆ S.1 :=
  Finset.erase_subset _ _

omit [Fintype V] in
theorem mem_range_suppIncl_erase (S : SuppSets V (p + 1)) (v u : S.1) :
    u ∈ Set.range (suppIncl (S.erase_subset v)) ↔ u ≠ v := by
  constructor
  · rintro ⟨u, rfl⟩ h
    exact ne_of_mem_erase u.2 (congrArg Subtype.val h)
  · exact fun h => ⟨⟨u.1, mem_erase.2 ⟨fun h' => h (Subtype.ext h'), u.2⟩⟩, rfl⟩

variable (p q) in
/-- The sign of the component of the first differential for the set `S` and the element `v`. -/
def firstSign (S : SuppSets V (p + 1)) (v : S.1) : ℤ := (-1) ^ (#{u | u < v} + p + q + 1)

omit [LinearOrder V] [LinearOrder W] in
theorem valueAt_eq_zero {n : ℕ} {f : L.Cell n → M} {θ : V → Finset W}
    (h : ∀ η : L.Cell n, η.1 = θ → f η = 0) : valueAt f θ = 0 := by
  by_cases h' : θ ∈ L ∧ size θ = n + 1
  · rw [valueAt_of_mem f h'.1 h'.2]
    exact h _ rfl
  · exact valueAt_of_not f h'

/-- **The first differential on cochains.** Let `f` be a cochain of `L` that vanishes on all cells
whose support does not have `p + 1` elements. The component of its coboundary for a set `S` with
`p + 2` elements is the sum over `v ∈ S` of the images of the components of `f` for the sets `S ∖ v`
under the restriction maps, with the signs `(-1)^{|{u ∈ S | u < v}| + p + q + 1}`. -/
theorem entryMap_coboundary {f : L.Cell (q + p) → M} (hf : ∀ η, #(supp η.1) ≠ p + 1 → f η = 0)
    (S : SuppSets V (p + 1)) :
    entryMap R L M (p + 1) q (coboundary R L M (q + p) f) S =
      ∑ v : S.1, firstSign p q S v •
        suppComapLin R L M q (S.erase_subset v) (entryMap R L M p q f (S.erase v)) := by
  funext η
  have hcard := card_suppSets S
  have h₀ : coboundary R L M (q + p) f
      (zeroExtCell L S.1 (q + p + 1) (fullCell _ q hcard η)) =
        ∑ v : S.1, ∑ w ∈ (η.1 v).1, joinSign (fun v => (η.1 v).1) v w •
          valueAt f (zeroExt S.1 (eraseAt (fun v => (η.1 v).1) v w)) := by
    refine (congrFun (coboundary_zeroExtCell f) _).trans ((coboundary_apply _ _).trans ?_)
    refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
    rw [valueAt_comp_zeroExtCell]
    rfl
  refine (entryMap_apply _ S η).trans ((congrArg _ h₀).trans ?_)
  rw [smul_sum, Finset.sum_apply]
  refine sum_congr rfl fun v _ => ?_
  rw [Pi.smul_apply, suppComapLin_apply]
  have hsize : size (fun v => (η.1 v).1) = q + (p + 1) + 1 := (fullCell _ q hcard η).2.2
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt (η.1 v).2.card_pos) with h | h
  · rw [sum_eq_zero fun w hw => ?_, smul_zero, ProductComplex.cochainValue, dite_eq_right,
      smul_zero]
    · intro h'
      have hr : v ∉ Set.range (suppIncl (S.erase_subset v)) := fun h' =>
        (mem_range_suppIncl_erase S v v).1 h' rfl
      have := ProductComplex.dim_comapCell_lt (strictMono_suppIncl (S.erase_subset v)).injective
        hr h
      rw [h'.2, η.2.2] at this
      exact lt_irrefl _ this
    · rw [valueAt_eq_zero fun θ hθ => hf θ ?_, smul_zero]
      rw [hθ, supp_zeroExt_of_full, S.2]
      · omega
      · intro u
        rcases eq_or_ne u v with rfl | hu
        · rw [eraseAt_self, ← card_pos, card_erase_of_mem hw]
          omega
        · rw [eraseAt_of_ne hu]
          exact (η.1 u).2
  · obtain ⟨w, hw⟩ := card_eq_one.1 h.symm
    rw [hw, sum_singleton]
    have hz : zeroExt S.1 (eraseAt (fun v => (η.1 v).1) v w) = zeroExt (S.erase v).1
        fun u => (ProductComplex.comapCell (suppIncl (S.erase_subset v)) W η.1 u).1 := by
      funext u
      by_cases hu : u ∈ (S.erase v).1
      · have hu' : u ∈ S.1 := S.erase_subset v hu
        rw [zeroExt_of_mem hu, zeroExt_of_mem hu', eraseAt_of_ne]
        · rfl
        · exact fun h => ne_of_mem_erase hu (congrArg Subtype.val h)
      · rw [zeroExt_of_notMem hu]
        by_cases hu' : u ∈ S.1
        · have huv : (⟨u, hu'⟩ : S.1) = v := by
            by_contra hne
            exact hu (mem_erase.2 ⟨fun h => hne (Subtype.ext h), hu'⟩)
          rw [zeroExt_of_mem hu', huv, eraseAt_self, hw, erase_singleton]
        · exact zeroExt_of_notMem hu'
    have hr : ProductComplex.cochainValue (entryMap R L M p q f (S.erase v))
        (ProductComplex.comapCell (suppIncl (S.erase_subset v)) W η.1) =
          (-1 : ℤ) ^ evenCard ((fun v => (η.1 v).1) ∘ suppIncl (S.erase_subset v)) •
            valueAt f (zeroExt S.1 (eraseAt (fun v => (η.1 v).1) v w)) := by
      refine (cochainValue_rho (card_suppSets (S.erase v)) _ _).trans ?_
      rw [hz]
      exact congrArg _ (valueAt_comp_zeroExtCell f _)
    rw [hr, smul_smul, smul_smul]
    congr 1
    have hj : joinExponent (fun v => (η.1 v).1) v w = ∑ u with u < v, #(η.1 u).1 := by
      rw [joinExponent, hw, filter_singleton, ite_eq_right (lt_irrefl w), card_empty, zero_add]
    rw [joinSign, hj, firstSign, ← pow_add, ← pow_add, neg_one_pow_congr]
    have hev := even_evenCard_add (strictMono_suppIncl (S.erase_subset v))
      (mem_range_suppIncl_erase S v) (fun v => (η.1 v).1) h.symm
    rw [hsize, Nat.even_iff] at hev
    rw [Nat.even_iff, Nat.even_iff]
    omega

end Cochains

/-! ### The first differential -/

section Differential

omit [LinearOrder V] [LinearOrder W] [Fintype V] in
theorem sum_zsmul_class {ι : Type*} [Fintype ι] {K : CochainComplex (ModuleCat.{u} R) ℕ}
    {Z : Type*} [AddCommGroup Z] [Module R Z] {j : Z →ₗ[R] K.X q}
    {hj : ∀ z, K.d q (q + 1) (j z) = 0} (z : Z) (a : ι → ℤ) (y : ι → K.X q)
    (hy : ∀ i, K.d q (q + 1) (y i) = 0) (h : j z = ∑ i, a i • y i) :
    K.moduleCatHomologyClass (CochainComplex.next ℕ q) j hj z = ∑ i, a i •
      K.moduleCatHomologyClass (CochainComplex.next ℕ q)
        (Submodule.subtype (LinearMap.ker (K.d q (q + 1)).hom)) (fun z => z.2) ⟨y i, hy i⟩ := by
  simp only [← map_zsmul]
  rw [← map_sum]
  refine moduleCatHomologyClass_congr _ _ _ _ (h.trans ?_)
  rw [map_sum]
  rfl

/-- **The first differential.** On the entries `E₁^{p,q} ≅ ∏_S H^q(Hom(T[S], G))` the differential
`d₁` maps a family `ξ` to the family with the components
`∑_{v ∈ S} (-1)^{|{u ∈ S | u < v}| + p + q + 1} i_v^*(ξ_{S ∖ v})`, where `i_v^*` is induced by the
restriction from `S` to `S ∖ v`. -/
theorem firstPageEquiv_d (ξ : ((suppSS R L M).spectralSequence.page 1).X ((p : ℤ), (q : ℤ)))
    (S : SuppSets V (p + 1)) :
    firstPageEquiv R L M (p + 1) q (((suppSS R L M).spectralSequence.page 1).d ((p : ℤ), (q : ℤ))
        (((p + 1 : ℕ) : ℤ), (q : ℤ)) ξ) S =
      ∑ v : S.1, firstSign p q S v • HomologicalComplex.homologyMap
        (suppComap R L M (S.erase_subset v)) q (firstPageEquiv R L M p q ξ (S.erase v)) := by
  have hn : (p : ℤ) + q = (q + p : ℕ) := by push_cast; ring
  have hn' : (p : ℤ) + 1 + q = (q + p + 1 : ℕ) := by push_cast; ring
  obtain ⟨x, hx⟩ := surjective_entryClass (firstPageEquiv R L M p q ξ)
  obtain ⟨f, hf, hfx⟩ := exists_entryMap_eq (R := R) (L := L) (entryMap R L M p q x.1)
  have hfm : f ∈ suppFiltration R L M p (q + p) :=
    mem_suppFiltration.2 fun η hη => hf η (by omega)
  have hfz : f ∈ CochainFiltration.natZ (suppFiltration R L M) 1 p (q + p) :=
    mem_natZ_one_of_d_entryMap hfm fun S => by
      rw [hfx]
      exact (ProductComplex.cellCochainComplex_d_apply _).symm.trans (d_entryMap_eq_zero x S)
  have hξ : ξ = CochainFiltration.natClass suppFiltration_anti d_mem_suppFiltration zero_le_one hn
      ⟨f, hfz⟩ := by
    refine (firstPageEquiv R L M p q).injective ?_
    rw [firstPageEquiv_natClass, ← hx]
    exact funext fun S => moduleCatHomologyClass_congr _ _ _ _ (congrFun hfx S).symm
  have hd := CochainFiltration.page_d_natClass suppFiltration_anti d_mem_suppFiltration zero_le_one
    hn hn' ⟨f, hfz⟩
  rw [hξ]
  refine (congrArg (fun y => firstPageEquiv R L M (p + 1) q y S) hd).trans ?_
  refine (congrFun (firstPageEquiv_natClass (p := p + 1) hn' _) S).trans ?_
  simp only [firstPageEquiv_natClass]
  refine (sum_zsmul_class _ (firstSign p q S)
    (fun v => suppComapLin R L M q (S.erase_subset v) (entryMap R L M p q f (S.erase v)))
    (fun v => ?_) ?_).trans (sum_congr rfl fun v _ => congrArg _ ?_)
  · exact d_suppComapLin _ (d_entryMap_eq_zero ⟨f, hfz⟩ (S.erase v))
  · refine Eq.trans ?_ (entryMap_coboundary (R := R) hf S)
    exact congrArg (fun g => entryMap R L M (p + 1) q g S) (cochainComplex_d_apply f)
  · refine Eq.trans ?_ (HomologicalComplex.homologyMap_moduleCatHomologyClass
      (CochainComplex.next ℕ q) (entryAt R L M q 1 (S.erase v))
      (fun x => d_entryMap_eq_zero x (S.erase v)) (suppComap R L M (S.erase_subset v))
      (((suppComap R L M (S.erase_subset v)).f q).hom ∘ₗ entryAt R L M q 1 (S.erase v))
      (fun x => ?_) LinearMap.id (fun _ => rfl) ⟨f, hfz⟩).symm
    · exact moduleCatHomologyClass_congr _ _ _ _ rfl
    · exact d_suppComapLin _ (d_entryMap_eq_zero x (S.erase v))

/-- **The first differential for coefficients of characteristic `2`**: the component for the set `S`
is the sum over `v ∈ S` of the images of the components for the sets `S ∖ v`. -/
theorem firstPageEquiv_d_of_charTwo [CharP R 2]
    (ξ : ((suppSS R L M).spectralSequence.page 1).X ((p : ℤ), (q : ℤ))) (S : SuppSets V (p + 1)) :
    firstPageEquiv R L M (p + 1) q (((suppSS R L M).spectralSequence.page 1).d ((p : ℤ), (q : ℤ))
        (((p + 1 : ℕ) : ℤ), (q : ℤ)) ξ) S =
      ∑ v : S.1, HomologicalComplex.homologyMap (suppComap R L M (S.erase_subset v)) q
        (firstPageEquiv R L M p q ξ (S.erase v)) :=
  (firstPageEquiv_d ξ S).trans
    (sum_congr rfl fun _ _ => ProductComplex.neg_one_pow_smul_of_charTwo R _ _)

end Differential

end TopComb.JoinComplex
