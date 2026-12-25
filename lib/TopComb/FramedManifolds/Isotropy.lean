module

public import TopComb.FramedManifolds.NullBordism
public import TopComb.FramedManifolds.Transfer

@[expose] public section

/-!
# Classes that extend over a bordism

Let `Z ⊆ X × ℝ` be the bordism of a null-homotopy `h` of a collapse map
(`TopComb.FramedManifolds.Bordism`) and suppose that for `t ≤ -1` the map `h(·, t)` is the collapse
map of finitely many framed embeddings `eⱼ : M × F → X` with disjoint images, that is
`h(eⱼ(m, z), t) = z`, and `h(x, t) = ∞` for `x` outside the images. The end of `Z` consists of the
parallel copies `eⱼ(M × y) × (-∞, -1]`, where `y` is the regular value; they are the zero sections
of the framed embeddings `(m, z) ↦ eⱼ(m, y + z)` (`TopComb.FramedManifolds.FramedEmbedding.shift`).

Let `x` be a class of a neighbourhood of `Z` and let `xⱼ` be its restriction to the `j`-th copy of
`M`. Then `∑ⱼ (eⱼ)_!(xⱼ) = 0` for the transfers to `(X, X ∖ Q)`, if `Z ⊆ Q × ℝ`
(`TopComb.FramedManifolds.sum_transfer_eq_zero`). The product of `x` with the pull back of a class
of `(F, F ∖ 0)` is a class of `(X × ℝ, X × ℝ ∖ Z)`. Its restrictions to the slices `X × t` agree in
`(X, X ∖ Q)`, and one of the slices does not meet `Z`. No duality for `Z` is used.
-/

noncomputable section

open Set Topology Filter

namespace TopComb.FramedManifolds

section Slices

variable {k : Type} [CommRing k] {X : Type} [TopologicalSpace X]

/-- The slice `x ↦ (x, t)`. -/
def slice (X : Type) [TopologicalSpace X] (t : ℝ) : C(X, X × ℝ) := ⟨fun x => (x, t), by fun_prop⟩

/-- **Slices**: let `Z ⊆ Q × ℝ` be a set that does not meet the slice at `t₁`. Then the restriction
of a class of `(X × ℝ, X × ℝ ∖ Z)` to every slice is zero in the cohomology of `(X, X ∖ Q)`. -/
theorem pairPull_slice_eq_zero {Z : Set (X × ℝ)} {Q : Set X} (hZ : ∀ p ∈ Z, p.1 ∈ Q) {t₁ : ℝ}
    (h₁ : ∀ x, (x, t₁) ∉ Z) (t : ℝ) (ht : MapsTo (slice X t) Qᶜ Zᶜ) (n : ℕ)
    (a : PairH k (X × ℝ) Zᶜ n) : pairPull (slice X t) ht n a = 0 := by
  have h₂ : MapsTo (slice X t₁) Qᶜ Zᶜ := fun x _ => h₁ x
  let H : (slice X t).Homotopy (slice X t₁) :=
    { toFun := fun p => (p.2, (1 - (p.1 : ℝ)) * t + p.1 * t₁)
      continuous_toFun := by fun_prop
      map_zero_left := fun x => by simp [slice]
      map_one_left := fun x => by simp [slice] }
  rw [pairPull_eq_of_homotopy ht h₂ H (fun s x hx hp => hx (hZ _ hp)), pairPull_eq_zero h₂ h₁,
    LinearMap.zero_apply]

end Slices

section Shift

variable {M F X : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace M] [CompactSpace M]
  [NormedAddCommGroup F]

/-- **Parallel copies**: the framed embedding `(m, z) ↦ e(m, y + z)`, whose zero section is the
parallel copy `e(M × y)`. -/
def FramedEmbedding.shift (e : FramedEmbedding M F X) (y : F) : FramedEmbedding M F X where
  toMap := e.toMap.comp ⟨fun z => (z.1, y + z.2), by fun_prop⟩
  isOpenEmbedding := e.isOpenEmbedding.comp
    ((Homeomorph.refl M).prodCongr (Homeomorph.addLeft y)).isOpenEmbedding
  isClosed_core := (isCompact_range (by fun_prop)).isClosed

theorem FramedEmbedding.shift_apply (e : FramedEmbedding M F X) (y : F) (z : M × F) :
    (e.shift y).toMap z = e.toMap (z.1, y + z.2) := rfl

end Shift

section Shrink

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {ε : ℝ}

/-- The radial map `z ↦ (ε / (1 + ‖z‖)) z` of a normed space into the ball of radius `ε`. -/
def shrink (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (ε : ℝ) : C(F, F) :=
  ⟨fun z => (ε / (1 + ‖z‖)) • z, by
    refine (continuous_const.div (by fun_prop) fun z => ?_).smul continuous_id
    positivity⟩

theorem norm_shrink_lt (hε : 0 < ε) (z : F) : ‖shrink F ε z‖ < ε := by
  have h : 0 < 1 + ‖z‖ := by positivity
  change ‖(ε / (1 + ‖z‖)) • z‖ < ε
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ h]
  nlinarith [norm_nonneg z]

/-- The radial homotopy from the identity to `shrink F ε`. -/
def shrinkHomotopy (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (ε : ℝ) :
    (ContinuousMap.id F).Homotopy (shrink F ε) where
  toFun p := ((1 - (p.1 : ℝ)) + p.1 * (ε / (1 + ‖p.2‖))) • p.2
  continuous_toFun := by
    refine Continuous.smul (Continuous.add (by fun_prop) (Continuous.mul (by fun_prop)
      (continuous_const.div (by fun_prop) fun z => ?_))) continuous_snd
    positivity
  map_zero_left z := by simp
  map_one_left z := by simp [shrink]

theorem shrinkHomotopy_ne_zero (hε : 0 < ε) (t : unitInterval) {z : F} (hz : z ≠ 0) :
    shrinkHomotopy F ε (t, z) ≠ 0 := by
  refine smul_ne_zero (ne_of_gt ?_) hz
  have h₁ : 0 < ε / (1 + ‖z‖) := by positivity
  rcases eq_or_lt_of_le t.2.2 with h | h
  · change 0 < (1 - (t : ℝ)) + t * (ε / (1 + ‖z‖))
    rw [h]
    linarith
  · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg t.2.1 h₁.le)

end Shrink

section Bordism

variable {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {M : Type} [TopologicalSpace M] [CompactSpace M] {ι : Type}

/-- **Null-homotopies of collapse maps**: `h(eⱼ(m, z), t) = z` and `h(x, t) = ∞` outside the images
of the framed embeddings `eⱼ`, for `t ≤ -1`. -/
structure IsCollapseEnd (h : X × ℝ → OnePoint F) (e : ι → FramedEmbedding M F X) : Prop where
  apply_eq : ∀ j z t, t ≤ -1 → h ((e j).toMap z, t) = (z.2 : OnePoint F)
  exists_eq : ∀ x t, t ≤ -1 → h (x, t) ≠ OnePoint.infty → ∃ j z, (e j).toMap z = x

variable {h : X × ℝ → OnePoint F} {e : ι → FramedEmbedding M F X} (B : Bordism h)

/-- **The end of the bordism** is the union of the parallel copies `eⱼ(M × y)`: the slices of `Z` at
`t ≤ -1` are the unions of the zero sections of the framed embeddings `(m, z) ↦ eⱼ(m, y + z)`. -/
theorem IsCollapseEnd.mem_fibre_iff (H : IsCollapseEnd h e) {x : X} {t : ℝ} (ht : t ≤ -1) :
    (x, t) ∈ B.fibre ↔ x ∈ ⋃ j, ((e j).shift B.value).core := by
  rw [B.mem_fibre_iff_of_le ht, mem_iUnion]
  constructor
  · intro hx
    obtain ⟨j, z, rfl⟩ := H.exists_eq x t ht (hx ▸ OnePoint.coe_ne_infty _)
    rw [H.apply_eq j z t ht] at hx
    refine ⟨j, z.1, congrArg (e j).toMap (Prod.ext rfl ?_)⟩
    exact (add_zero _).trans (OnePoint.coe_injective hx).symm
  · rintro ⟨j, m, rfl⟩
    exact (H.apply_eq j (m, B.value + 0) t ht).trans (by rw [add_zero])

/-- The `j`-th copy of `M` at the end of the bordism, as a map to a subset that contains `Z`. -/
def endMap (H : IsCollapseEnd h e) {E : Set (X × ℝ)} (hE : B.fibre ⊆ E) (j : ι) : C(M, E) where
  toFun m := ⟨(((e j).shift B.value).toMap (m, 0), -1),
    hE ((H.mem_fibre_iff B le_rfl).2 (mem_iUnion.2 ⟨j, m, rfl⟩))⟩
  continuous_toFun := by fun_prop

variable {k : Type} [CommRing k] {r p n : ℕ}

/-- The map `f - y` of the bordism, on a subset of the set where `h ≠ ∞`. -/
def Bordism.height {E : Set (X × ℝ)} (hEO : ∀ q ∈ E, h q ≠ OnePoint.infty) : C(E, F) where
  toFun q := B.toFun q - B.value
  continuous_toFun := by
    refine Continuous.sub (continuous_iff_continuousAt.2 fun q : E => ?_) continuous_const
    exact (B.contDiffAt q.1 (hEO q.1 q.2)).continuousAt.comp continuousAt_subtype_val

/-- **The product with the class of the normal bundle near the end**: a class `a` of
`(X × ℝ, X × ℝ ∖ Z)` that restricts to `x ⌣ (f - y)^*u` on a neighbourhood `E` of `Z` restricts to
`xⱼ × u` along the framed embedding `(m, z) ↦ (eⱼ(m, y + z), -1)`. -/
theorem pairPull_end_eq (H : IsCollapseEnd h e) {E : Set (X × ℝ)} (hE : IsOpen E)
    (hZE : B.fibre ⊆ E) (hEO : ∀ q ∈ E, h q ≠ OnePoint.infty) (u : PairH k F {0}ᶜ r)
    (hn : p + r = n) (x : AbsH k E p) (a : PairH k (X × ℝ) B.fibreᶜ n)
    (hu : MapsTo (B.height hEO) {q : E | q.1 ∉ B.fibre} {0}ᶜ)
    (hv : MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(E, X × ℝ)) {q : E | q.1 ∉ B.fibre}
      B.fibreᶜ)
    (ha : pairPull (⟨Subtype.val, continuous_subtype_val⟩ : C(E, X × ℝ)) hv n a =
      cupPull _ (ContinuousMap.id E) hn (pairPull (B.height hEO) hu r u) x) (j : ι)
    (hj : MapsTo ((slice X (-1)).comp ((e j).shift B.value).toMap) {z | z.2 ≠ 0} B.fibreᶜ) :
    pairPull ((slice X (-1)).comp ((e j).shift B.value).toMap) hj n a =
      crossClass M u hn (absPull (endMap B H hZE j) p x) := by
  -- a radius `ε` such that `E` contains the image of `M × B(0, ε)`
  let s : C(M × F, X × ℝ) := (slice X (-1)).comp ((e j).shift B.value).toMap
  have hs0 (m : M) : s (m, 0) ∈ E := (endMap B H hZE j m).2
  obtain ⟨U, V, -, hV, hU, h0V, hUV⟩ := generalized_tube_lemma (isCompact_univ (X := M))
    (isCompact_singleton (x := (0 : F))) (hE.preimage s.continuous) (by
      rintro ⟨m, z⟩ ⟨-, rfl⟩
      exact hs0 m)
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV 0 (h0V rfl)
  have hsE (m : M) {z : F} (hz : ‖z‖ < ε) : s (m, z) ∈ E :=
    hUV ⟨hU (mem_univ m), hεV (by simpa using hz)⟩
  -- the retraction `σ` of `M × F` into `M × B(0, ε)`
  let σ : C(M × F, M × F) := (ContinuousMap.id M).prodMap (shrink F ε)
  have hσ0 (z : F) (hz : z ≠ 0) : shrink F ε z ≠ 0 := by
    have := shrinkHomotopy_ne_zero hε 1 hz
    rwa [(shrinkHomotopy F ε).apply_one] at this
  have hσ : MapsTo σ {z | z.2 ≠ 0} {z | z.2 ≠ 0} := fun z hz => hσ0 z.2 hz
  let Hσ : (ContinuousMap.id (M × F)).Homotopy σ :=
    { toFun := fun q => (q.2.1, shrinkHomotopy F ε (q.1, q.2.2))
      continuous_toFun := by fun_prop
      map_zero_left := fun z => Prod.ext rfl ((shrinkHomotopy F ε).apply_zero z.2)
      map_one_left := fun z => Prod.ext rfl ((shrinkHomotopy F ε).apply_one z.2) }
  have hσ' (b : PairH k (M × F) {z | z.2 ≠ 0} n) : pairPull σ hσ n b = b := by
    have h₁ := pairPull_eq_of_homotopy (k := k) (fun _ hz => hz) hσ Hσ
      (fun t z hz => shrinkHomotopy_ne_zero hε t hz) n
    exact (DFunLike.congr_fun h₁ b).symm.trans (pairPull_id _ n b)
  -- the map `φ` of `M × F` into `E`
  let φ : C(M × F, E) := ⟨fun z => ⟨s (σ z), hsE z.1 (norm_shrink_lt hε z.2)⟩, by fun_prop⟩
  have hφ : MapsTo φ {z | z.2 ≠ 0} {q : E | q.1 ∉ B.fibre} := fun z hz => hj (hσ hz)
  have h₁ : pairPull s hj n a = pairPull φ hφ n
      (pairPull (⟨Subtype.val, continuous_subtype_val⟩ : C(E, X × ℝ)) hv n a) := by
    rw [← hσ' (pairPull s hj n a), pairPull_pairPull, pairPull_pairPull]
    rfl
  -- the class of the fibre
  have h₂ : (B.height hEO).comp φ = (shrink F ε).comp (ContinuousMap.snd : C(M × F, F)) := by
    ext z
    have h₃ : h (φ z).1 = (B.value + shrink F ε z.2 : F) := H.apply_eq j _ (-1) le_rfl
    have h₄ := B.eq_of_le (φ z).1 le_rfl (hEO _ (φ z).2)
    have h₅ : B.toFun (φ z).1 = B.value + shrink F ε z.2 :=
      OnePoint.coe_injective (h₄.symm.trans h₃)
    change B.toFun (φ z).1 - B.value = shrink F ε z.2
    rw [h₅, add_sub_cancel_left]
  have h₆ : pairPull φ hφ r (pairPull (B.height hEO) hu r u) =
      pairPull (ContinuousMap.snd : C(M × F, F)) (fun _ hz => hz) r u := by
    have hσ₁ : MapsTo (shrink F ε) ({0}ᶜ : Set F) {0}ᶜ := hσ0
    have h₇ := DFunLike.congr_fun (pairPull_eq_of_homotopy (k := k) (A := ({0}ᶜ : Set F))
      (fun _ hz => hz) hσ₁ (shrinkHomotopy F ε) (fun t z hz => shrinkHomotopy_ne_zero hε t hz) r) u
    replace h₇ := (pairPull_id _ r u).symm.trans h₇
    conv_rhs => rw [h₇]
    have hsnd : MapsTo (ContinuousMap.snd : C(M × F, F)) {z | z.2 ≠ 0} {0}ᶜ := fun _ hz => hz
    refine (pairPull_pairPull _ _ _ _ r u).trans ?_
    exact (DFunLike.congr_fun (pairPull_congr h₂ _ (hσ₁.comp hsnd) r) u).trans
      (pairPull_pairPull _ hsnd _ hσ₁ r u).symm
  -- the class of the base
  let c : C(M × F, E) := (endMap B H hZE j).comp (ContinuousMap.fst : C(M × F, M))
  let Hc : c.Homotopy φ :=
    { toFun := fun q => ⟨s (q.2.1, shrink F ε ((q.1 : ℝ) • q.2.2)),
        hsE q.2.1 (norm_shrink_lt hε _)⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun z => Subtype.ext (congrArg s (Prod.ext rfl (by simp [shrink])))
      map_one_left := fun z => Subtype.ext (congrArg s (Prod.ext rfl (by simp [σ]))) }
  have h₈ : absPull φ p x = absPull (ContinuousMap.fst : C(M × F, M)) p
      (absPull (endMap B H hZE j) p x) := by
    rw [← absPull_eq_of_homotopy (k := k) Hc p, absPull_absPull]
  rw [h₁, ha, pairPull_cupPull, h₆]
  have h₉ := cupPull_comp (A := {z : M × F | z.2 ≠ 0}) (ContinuousMap.id (M × F)) φ hn
    (pairPull (ContinuousMap.snd : C(M × F, F)) (fun _ hz => hz) r u) x
  have h₁₀ := cupPull_comp (A := {z : M × F | z.2 ≠ 0}) (ContinuousMap.id (M × F))
    (ContinuousMap.fst : C(M × F, M)) hn
    (pairPull (ContinuousMap.snd : C(M × F, F)) (fun _ hz => hz) r u)
    (absPull (endMap B H hZE j) p x)
  rw [h₈] at h₉
  exact h₉.trans h₁₀.symm

/-- **Classes that extend over the bordism**: let `x` be a class of an open neighbourhood `E` of
the bordism `Z ⊆ Q × ℝ` of a null-homotopy of the collapse map of finitely many framed embeddings
`eⱼ`, and let `xⱼ` be its restrictions to the copies of `M`. Then `∑ⱼ (eⱼ)_!(xⱼ) = 0`. -/
theorem sum_transfer_eq_zero [Fintype ι] (H : IsCollapseEnd h e)
    (hd : ∀ i j z w, (e i).toMap z = (e j).toMap w → i = j) {t₁ : ℝ}
    (ht₁ : ∀ x, h (x, t₁) = OnePoint.infty) {E : Set (X × ℝ)} (hE : IsOpen E)
    (hZE : B.fibre ⊆ E) (hEO : ∀ q ∈ E, h q ≠ OnePoint.infty) (u : PairH k F {0}ᶜ r)
    (hn : p + r = n) (x : AbsH k E p) {Q : Set X} (hQ : ∀ q ∈ B.fibre, q.1 ∈ Q)
    (hQj : ∀ j, ((e j).shift B.value).core ⊆ Q) :
    ∑ j, ((e j).shift B.value).transfer u hn (hQj j) (absPull (endMap B H hZE j) p x) = 0 := by
  have hu : MapsTo (B.height hEO) {q : E | q.1 ∉ B.fibre} {0}ᶜ := fun q hq h₀ =>
    hq ⟨hEO q q.2, sub_eq_zero.1 h₀⟩
  have hv : MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(E, X × ℝ)) {q : E | q.1 ∉ B.fibre}
    B.fibreᶜ := fun q hq => hq
  obtain ⟨a, ha⟩ := (bijective_pairPull_of_isOpenEmbedding (k := k) hE.isOpenEmbedding_subtypeVal
    (e := (⟨Subtype.val, continuous_subtype_val⟩ : C(E, X × ℝ))) B.isClosed_fibre
    (fun q hq => ⟨⟨q, hZE hq⟩, rfl⟩) hv (fun q hq => hq) n).2
      (cupPull _ (ContinuousMap.id E) hn (pairPull (B.height hEO) hu r u) x)
  let K : Set X := ⋃ j, ((e j).shift B.value).core
  have hKQ : K ⊆ Q := iUnion_subset hQj
  have hs : MapsTo (slice X (-1)) Kᶜ B.fibreᶜ := fun x hx hx' =>
    hx ((H.mem_fibre_iff B le_rfl).1 hx')
  have hm (j : ι) : MapsTo ((e j).shift B.value).toMap {z | z.2 ≠ 0} Kᶜ := by
    intro z hz hzK
    obtain ⟨i, m, hi⟩ := mem_iUnion.1 hzK
    obtain rfl : i = j := hd i j _ _ hi
    exact hz ((((e i).shift B.value).mem_core_iff z).1 ⟨m, hi⟩)
  have h₁ := sum_transfer_eq (fun j => (e j).shift B.value)
    (fun i j z w hzw => hd i j _ _ hzw) u hn rfl hKQ hQj
    (fun j => absPull (endMap B H hZE j) p x) (pairPull (slice X (-1)) hs n a) hm (fun j =>
      (pairPull_pairPull _ (hm j) _ hs n a).trans <|
        pairPull_end_eq B H hE hZE hEO u hn x a hu hv ha j _)
  refine h₁.symm.trans ((pairPull_pairPull _ (mapsTo_id_compl hKQ) _ hs n a).trans ?_)
  exact pairPull_slice_eq_zero (t₁ := t₁) hQ (fun x hx => hx.1 (ht₁ x)) _ _ n a

end Bordism

end TopComb.FramedManifolds
