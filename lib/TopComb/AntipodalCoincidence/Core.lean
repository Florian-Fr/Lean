module

public import TopComb.AntipodalCoincidence.OddDegree
public import TopComb.AntipodalCoincidence.SupportSubcomplex
public import TopComb.AntipodalCoincidence.Staircase
public import TopComb.AntipodalCoincidence.Homotopies
public import TopComb.Index.Spaces

@[expose] public section

/-!
# Antipodal coincidence of supports: the case `n = 2k`

Let `K` be a finite simplicial complex all of whose faces have at most `k + 1` vertices, `k ≥ 1`.
Then for every continuous map `f : S^{2k} → |K|` there is a point `x` such that the supports of
`f x` and `f (-x)` meet (`TopComb.AntipodalCoincidence.exists_not_disjoint_support`). This is the
combinatorial core of the antipodal coincidence theorem for maps of spheres into complexes
(E. V. Shchepin, *On a problem of L. A. Tumarkin*, Sov. Math. Dokl. 15 (1974); J. Jaworowski,
*Periodic coincidence for maps of spheres*, Kobe J. Math. 17 (2000); see also H. Hopf,
Fund. Math. 28 (1937). The bound `2k ≤ n` is sharp: M. Izydorek, J. Jaworowski, *Antipodal
coincidence for maps of spheres into complexes*, Proc. AMS 123 (1995).)
in its sharp case `n = 2k`.

Proof (by contradiction). Assume the supports are always disjoint.
1. The staircase square `K × K` realizes `|K| × |K|`. Its faces with disjoint projections span a
   subcomplex `D` (the deleted product), and `h(x) = (f x, f(-x))` maps `S^{2k}` to `D` with
   `h(-x) = swap(h x)`.
2. The swap acts on `D` without fixed vertices; the coordinates `x(i, j) - x(j, i)` (`i < j`) and
   the moment map give an odd map `e : D → S^{2k}`, since faces have at most `2k + 1` vertices.
   So `e ∘ h` is odd and acts nontrivially on `H_{2k}` (`singularHomologyMap_ne_zero_of_odd`).
3. `|K × K|` has no cells above dimension `2k`, so `H_{2k}(D) → H_{2k}(|K × K|)` is injective
   (`injective_singularHomologyMap_supportSet`).
4. In `|K × K|`, `h` is homotopic to `x ↦ (F x, F (-x))` where `F = ρ ∘ f ∘ ψ` is constant equal
   to a vertex `v` on the lower hemisphere (`ψ` the hemisphere collapse, `ρ` the vertex push). This
   map lands in the subcomplex of faces with one projection inside `{v}`, of dimension `k < 2k`,
   so it is zero on `H_{2k}` (`singularHomologyMap_supportSet_eq_zero`).
Hence `h` is zero on `H_{2k}`, and so is `e ∘ h`: a contradiction.
-/

noncomputable section

open Set Finset AbstractSimplicialComplex

namespace TopComb.AntipodalCoincidence

open Examples

variable {ι : Type} [Fintype ι] [LinearOrder ι] {K : AbstractSimplicialComplex ι}

/-! ### The deleted product and the wedge -/

/-- A finite set of pairs whose two projections are disjoint. -/
def Deleted (σ : Finset (ι × ι)) : Prop :=
  Disjoint (σ.image Prod.fst) (σ.image Prod.snd)

/-- A finite set of pairs with one projection inside `{v}`. -/
def Wedge (v : ι) (σ : Finset (ι × ι)) : Prop :=
  σ.image Prod.fst ⊆ {v} ∨ σ.image Prod.snd ⊆ {v}

omit [Fintype ι] in
theorem downClosed_deleted : DownClosed (K.orderedProd K) (Deleted (ι := ι)) := by
  intro σ _ h τ hτ _
  exact disjoint_of_subset_left (image_subset_image hτ)
    (disjoint_of_subset_right (image_subset_image hτ) h)

omit [Fintype ι] in
theorem downClosed_wedge (v : ι) : DownClosed (K.orderedProd K) (Wedge v) := by
  intro σ _ h τ hτ _
  rcases h with h | h
  · exact Or.inl ((image_subset_image hτ).trans h)
  · exact Or.inr ((image_subset_image hτ).trans h)

omit [Fintype ι] in
theorem card_le_of_mem_orderedProd_self {k : ℕ} (hK : ∀ σ ∈ K, σ.card ≤ k + 1)
    {σ : Finset (ι × ι)} (hσ : σ ∈ K.orderedProd K) : σ.card ≤ 2 * k + 1 := by
  have h := card_add_one_le_of_mem_orderedProd hσ
  have h1 := hK _ (image_fst_mem_of_mem_orderedProd hσ)
  have h2 := hK _ (image_snd_mem_of_mem_orderedProd hσ)
  omega

omit [Fintype ι] in
theorem card_le_of_wedge {k : ℕ} (hK : ∀ σ ∈ K, σ.card ≤ k + 1) {v : ι}
    {σ : Finset (ι × ι)} (hσ : σ ∈ K.orderedProd K) (hw : Wedge v σ) : σ.card ≤ k + 1 := by
  have h := card_add_one_le_of_mem_orderedProd hσ
  have h1 := hK _ (image_fst_mem_of_mem_orderedProd hσ)
  have h2 := hK _ (image_snd_mem_of_mem_orderedProd hσ)
  rcases hw with hw | hw
  · have := Finset.card_le_card hw
    rw [Finset.card_singleton] at this
    omega
  · have := Finset.card_le_card hw
    rw [Finset.card_singleton] at this
    omega

/-! ### The swap on the deleted product and an odd map to the sphere -/

omit [Fintype ι] in
theorem deleted_image_swap {σ : Finset (ι × ι)} (h : Deleted σ) : Deleted (σ.image Prod.swap) := by
  unfold Deleted at h ⊢
  rw [Finset.image_image, Finset.image_image]
  exact h.symm

omit [Fintype ι] in
theorem swapMap_mem_deleted (x : supportSet (K.orderedProd K) Deleted) :
    swapMap K x.1 ∈ supportSet (K.orderedProd K) Deleted := by
  change Deleted (swapMap K x.1).1.support
  rw [support_swapMap]
  exact deleted_image_swap x.2

/-- The swap restricted to the deleted product. -/
def deletedSwap (K : AbstractSimplicialComplex ι) :
    C(supportSet (K.orderedProd K) Deleted, supportSet (K.orderedProd K) Deleted) where
  toFun x := ⟨swapMap K x.1, swapMap_mem_deleted x⟩
  continuous_toFun := ((swapMap K).continuous.comp continuous_subtype_val).subtype_mk _

/-- The pairs `(i, j)` with `i < j`, one from each orbit of the swap off the diagonal. -/
def orbitReps (ι : Type) [Fintype ι] [LinearOrder ι] : Finset (ι × ι) :=
  univ.filter fun p => p.1 < p.2

/-- An enumeration of `orbitReps`. -/
def orbitRep (i : Fin (orbitReps ι).card) : ι × ι := ((orbitReps ι).equivFin.symm i).1

theorem orbitRep_lt (i : Fin (orbitReps ι).card) : (orbitRep i).1 < (orbitRep i).2 :=
  (mem_filter.1 ((orbitReps ι).equivFin.symm i).2).2

theorem orbitRep_injective : Function.Injective (orbitRep (ι := ι)) := fun _ _ h =>
  (orbitReps ι).equivFin.symm.injective (Subtype.ext h)

theorem exists_orbitRep {p : ι × ι} (hp : p.1 < p.2) : ∃ i, orbitRep i = p :=
  ⟨(orbitReps ι).equivFin ⟨p, mem_filter.2 ⟨mem_univ _, hp⟩⟩, by simp [orbitRep]⟩

/-- The odd coordinates `x(i, j) - x(j, i)` on the deleted product. -/
def oddCoords (x : supportSet (K.orderedProd K) Deleted) : Fin (orbitReps ι).card → ℝ :=
  fun i => x.1.1 (orbitRep i) - x.1.1 (orbitRep i).swap

theorem continuous_oddCoords : Continuous (oddCoords (K := K)) := by
  refine continuous_pi fun i => ?_
  have hc := (continuous_realization_coe (K.orderedProd K)).comp
    (continuous_subtype_val (p := fun x => x ∈ supportSet (K.orderedProd K) Deleted))
  exact ((continuous_apply _).comp hc).sub ((continuous_apply _).comp hc)

theorem oddCoords_swap (x : supportSet (K.orderedProd K) Deleted) :
    oddCoords (deletedSwap K x) = -oddCoords x := by
  funext i
  simp only [oddCoords, Pi.neg_apply, neg_sub]
  change (swapMap K x.1).1 _ - (swapMap K x.1).1 _ = _
  rw [swapMap_apply_val, swapMap_apply_val, Prod.swap_swap]

theorem oddCoords_ne_zero (x : supportSet (K.orderedProd K) Deleted) : oddCoords x ≠ 0 := by
  intro h0
  obtain ⟨q, hq⟩ := CarrierExtension.support_nonempty x.1
  have hD : Deleted x.1.1.support := x.2
  have hq1 : q.1 ∈ x.1.1.support.image Prod.fst := mem_image_of_mem _ hq
  have hq2 : q.2 ∈ x.1.1.support.image Prod.snd := mem_image_of_mem _ hq
  have hne : q.1 ≠ q.2 := fun h => disjoint_left.1 hD hq1 (h ▸ hq2)
  have hswap : x.1.1 q.swap = 0 := by
    by_contra h
    have hs := Finsupp.mem_support_iff.2 h
    have : q.2 ∈ x.1.1.support.image Prod.fst := mem_image_of_mem Prod.fst hs
    exact disjoint_left.1 hD this hq2
  have hxq : x.1.1 q ≠ 0 := Finsupp.mem_support_iff.1 hq
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨i, hi⟩ := exists_orbitRep h
    have := congrFun h0 i
    simp only [oddCoords, hi, hswap, sub_zero, Pi.zero_apply] at this
    exact hxq this
  · obtain ⟨i, hi⟩ := exists_orbitRep (p := q.swap) h
    have := congrFun h0 i
    simp only [oddCoords, hi, Prod.swap_swap, hswap, zero_sub, Pi.zero_apply,
      neg_eq_zero] at this
    exact hxq this

theorem card_supp_oddCoords {k : ℕ} (hK : ∀ σ ∈ K, σ.card ≤ k + 1)
    (x : supportSet (K.orderedProd K) Deleted) : (supp (oddCoords x)).card ≤ 2 * k + 1 := by
  classical
  refine le_trans ?_ (card_le_of_mem_orderedProd_self hK (support_mem _ x.1))
  let g : Fin (orbitReps ι).card → ι × ι :=
    fun i => if x.1.1 (orbitRep i) ≠ 0 then orbitRep i else (orbitRep i).swap
  refine card_le_card_of_injOn g (fun i hi => ?_) (fun i _ j _ hij => ?_)
  · have hi' : x.1.1 (orbitRep i) - x.1.1 (orbitRep i).swap ≠ 0 := (mem_filter.1 hi).2
    simp only [g]
    split_ifs with h
    · exact Finsupp.mem_support_iff.2 h
    · refine Finsupp.mem_support_iff.2 fun h' => hi' ?_
      rw [not_not.1 h, h', sub_zero]
  · simp only [g] at hij
    have hi := orbitRep_lt i
    have hj := orbitRep_lt j
    split_ifs at hij with h1 h2 h2
    · exact orbitRep_injective hij
    · exfalso; rw [hij] at hi; exact lt_asymm hi hj
    · exfalso; rw [← hij] at hj; exact lt_asymm hi hj
    · exact orbitRep_injective (Prod.swap_injective hij)

/-- An odd map from the deleted product to `S^{2k}`. -/
theorem exists_odd_map_deleted {k : ℕ} (hK : ∀ σ ∈ K, σ.card ≤ k + 1) :
    ∃ e : C(supportSet (K.orderedProd K) Deleted, Sphere (2 * k)),
      ∀ x, e (deletedSwap K x) = -e x := by
  have hI : IndexLE (deletedSwap K) (2 * k) := by
    refine indexLE_of_coordinates
      (fun j x => Z2.momentMap _ (2 * k) (oddCoords x) j)
      (fun j => (continuous_apply j).comp ((Z2.continuous_momentMap _ _).comp
        continuous_oddCoords))
      (fun j x => by rw [oddCoords_swap, Z2.momentMap_neg]; rfl) (fun x => ?_)
    by_contra h
    exact Z2.momentMap_ne_zero (oddCoords_ne_zero x) (card_supp_oddCoords hK x)
      (funext fun j => not_not.1 (not_exists.1 h j))
  obtain ⟨u, hu1, huo⟩ := hI
  refine ⟨⟨fun x => ⟨u x, mem_sphere_zero_iff_norm.2 (hu1 x)⟩,
    (u.continuous.subtype_mk _)⟩, fun x => Subtype.ext ?_⟩
  exact huo x

/-! ### The main argument -/

/-- **Antipodal coincidence of supports** (the case `n = 2k` of the antipodal coincidence
theorem for maps of spheres into complexes, in the form used for labelings). Let `K` be a finite
simplicial complex with faces of at most `k + 1` vertices, `k ≥ 1`. Every continuous map
`f : S^{2k} → |K|` has a point `x` at which the supports of `f x` and `f (-x)` meet. -/
theorem exists_not_disjoint_support {k : ℕ} (hk : 1 ≤ k) (hK : ∀ σ ∈ K, σ.card ≤ k + 1)
    (f : C(Sphere (2 * k), K.Realization)) :
    ∃ x, ¬ Disjoint (f x).1.support (f (-x)).1.support := by
  classical
  by_contra! hdisj
  set P := K.orderedProd K
  set Φ := prodHomeo K
  -- the map to the deleted product
  let h : C(Sphere (2 * k), supportSet P Deleted) :=
    ⟨fun x => ⟨Φ.symm (f x, f (-x)), by
      change Deleted _
      unfold Deleted
      rw [image_fst_support_symm, image_snd_support_symm]
      exact hdisj x⟩, by fun_prop⟩
  have hh : ∀ x, h (-x) = deletedSwap K (h x) := by
    intro x
    apply Subtype.ext
    change Φ.symm (f (-x), f (-(-x))) = swapMap K (Φ.symm (f x, f (-x)))
    rw [neg_neg, ← prodHomeo_symm_swap]
    rfl
  obtain ⟨e, he⟩ := exists_odd_map_deleted hK
  have hodd : ∀ x, (e.comp h) (-x) = -(e.comp h) x := by
    intro x
    simp only [ContinuousMap.comp_apply, hh, he]
  have hne := singularHomologyMap_ne_zero_of_odd (by omega) (e.comp h) hodd
  -- injectivity on the deleted product
  have hinj := injective_singularHomologyMap_supportSet P Deleted downClosed_deleted
    (d := 2 * k) fun σ hσ _ => card_le_of_mem_orderedProd_self hK hσ
  -- the deformation to the wedge
  obtain ⟨v, hv⟩ := CarrierExtension.support_nonempty (f (southPole (2 * k)))
  set ρ := vertexPush (f (southPole (2 * k))) hv
  let F : C(Sphere (2 * k), K.Realization) := ρ.comp (f.comp (hemiCollapse (2 * k)))
  have hF : f.Homotopic F := by
    have h1 : (ContinuousMap.id K.Realization).comp (f.comp (ContinuousMap.id _)) = f := rfl
    rw [← h1]
    exact ((vertexPush_homotopic_id _ hv).symm).comp
      ((ContinuousMap.Homotopic.refl f).comp (hemiCollapse_homotopic_id _).symm)
  have hFlow : ∀ x : Sphere (2 * k), x.1 (Fin.last (2 * k)) ≤ 0 →
      F x = AbstractSimplicialComplex.vertex K v := by
    intro x hx
    simp only [F, ContinuousMap.comp_apply, hemiCollapse_of_le x hx, ρ, vertexPush_self]
  let Ψ : C(K.Realization × K.Realization, P.Realization) := ⟨Φ.symm, Φ.symm.continuous⟩
  let G0 : C(Sphere (2 * k), P.Realization) := Ψ.comp (f.prodMk (f.comp (antipode (2 * k))))
  let G1 : C(Sphere (2 * k), P.Realization) := Ψ.comp (F.prodMk (F.comp (antipode (2 * k))))
  have hG : G0.Homotopic G1 := by
    refine (ContinuousMap.Homotopic.refl _).comp ⟨?_⟩
    exact ContinuousMap.Homotopy.prod hF.some
      ((hF.comp (ContinuousMap.Homotopic.refl (antipode (2 * k))))).some
  have hG1 : ∀ x, G1 x ∈ supportSet P (Wedge v) := by
    intro x
    change Wedge v (Φ.symm (F x, F (-x))).1.support
    unfold Wedge
    rw [image_fst_support_symm, image_snd_support_symm]
    rcases le_total (x.1 (Fin.last (2 * k))) 0 with hx | hx
    · left
      rw [hFlow x hx, support_vertex]
    · right
      have : (-x).1 (Fin.last (2 * k)) ≤ 0 := by
        change -(x.1 (Fin.last (2 * k))) ≤ 0
        linarith
      rw [hFlow _ this, support_vertex]
  let h' : C(Sphere (2 * k), supportSet P (Wedge v)) := ⟨fun x => ⟨G1 x, hG1 x⟩, by fun_prop⟩
  have hzero' := singularHomologyMap_supportSet_eq_zero P (Wedge v) (downClosed_wedge v)
    (d := k) (n := 2 * k) (fun σ hσ hw => card_le_of_wedge hK hσ hw) (by omega) h'
  have hG0 : ContinuousMap.singularHomologyMap ℤ (2 * k) G0 = 0 := by
    rw [ContinuousMap.singularHomologyMap_eq_of_homotopic ℤ (2 * k) hG]
    have : G1 = (ContinuousMap.subtypeVal _).comp h' := rfl
    rw [this, ContinuousMap.singularHomologyMap_comp', hzero', LinearMap.comp_zero]
  have hzero : ContinuousMap.singularHomologyMap ℤ (2 * k) h = 0 := by
    ext y
    apply hinj
    rw [LinearMap.zero_apply, map_zero, ← LinearMap.comp_apply,
      ← ContinuousMap.singularHomologyMap_comp']
    have : (ContinuousMap.subtypeVal (supportSet P Deleted)).comp h = G0 :=
      ContinuousMap.ext fun x => rfl
    rw [this, hG0, LinearMap.zero_apply]
  apply hne
  rw [ContinuousMap.singularHomologyMap_comp', hzero, LinearMap.comp_zero]

/-- `exists_not_disjoint_support` for a finite vertex type without a chosen order. -/
theorem exists_not_disjoint_support_of_finite {V : Type} [Finite V]
    {L : AbstractSimplicialComplex V} {k : ℕ} (hk : 1 ≤ k) (hL : ∀ σ ∈ L, σ.card ≤ k + 1)
    (f : C(Sphere (2 * k), L.Realization)) :
    ∃ x, ¬ Disjoint (f x).1.support (f (-x)).1.support :=
  letI := Fintype.ofFinite V
  letI : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  exists_not_disjoint_support hk hL f

end TopComb.AntipodalCoincidence
