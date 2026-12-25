module

public import TopComb.Persistence.CorrespondenceInterleaving
public import TopComb.Nerve.Dowker
public import Mathlib.Algebra.Order.Monoid.Prod

/-!
# Stability of Dowker, ambient Čech, witness and Rips filtrations

For a function `Λ : L × W → ℝ` the *Dowker complex* at the scale `a` has as simplices the nonempty
finite subsets `σ` of `L` for which there is a `w ∈ W` with `Λ(l, w) ≤ a` for all `l ∈ σ`. The
ambient Čech complex of two subsets `L`, `W` of a metric space is the case of the distance function.
The *witness complex* and the *Rips complex* of a dissimilarity function are defined analogously.
All are filtered by `a ∈ ℝ`.

* `TopComb.Persistence.dowkerInterleaving`: correspondences between `L`, `L'` and between `W`, `W'`
  of distortion at most `ε` give an `ε`-interleaving of the persistent homology of the Dowker
  complexes.
* `TopComb.Persistence.nonempty_homotopyEquiv_dowkerComplex`: exchanging `L` and `W` does not change
  the homotopy type at each scale.
* `TopComb.Persistence.nonempty_interleaving_ambientCech`: the case of subsets `L`, `L'` of a metric
  space of Hausdorff distance less than `ε`.
* `TopComb.Persistence.witnessInterleaving`, `nonempty_interleaving_witness`: a perturbation of the
  set of witnesses.
* `TopComb.Persistence.ripsInterleaving`: Rips complexes of dissimilarity functions.
* `TopComb.Persistence.functionRipsInterleaving`, `functionRipsBifiltrationInterleaving`: Rips
  complexes of metric spaces with a real-valued function, filtered by the maximum of scale and
  function value, or by both parameters.

The sources are F. Chazal, V. de Silva, S. Oudot, *Persistence stability for geometric complexes*,
Geom. Dedicata 173 (2014), 193–214, arXiv:1207.3885, Section 4.2, and F. Chazal, D. Cohen-Steiner,
L. Guibas, F. Mémoli, S. Oudot, *Gromov–Hausdorff stable signatures for shapes using persistence*,
Comput. Graph. Forum 28 (2009), 1393–1403. -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology AbstractSimplicialComplex PaperLib.CategoryTheory
open Metric (IsCorrespondence)
open scoped Classical ContinuousMap

universe u v w

namespace TopComb.Persistence

variable (C : Type v) [Category.{w} C] [Limits.HasCoproducts.{u} C]
  [Preadditive C] [CategoryWithHomology C] (R : C) (i : ℕ)

section Dowker

variable {L L' : Type u} {W W' : Type*}

/-- The Dowker complex of `Λ : L × W → ℝ` at the scale `a`: the nonempty finite sets `σ ⊆ L` with a
`w ∈ W` such that `Λ(l, w) ≤ a` for all `l ∈ σ`. -/
def dowkerComplex (Λ : L → W → ℝ) (a : ℝ) : PreAbstractSimplicialComplex L where
  faces := {σ | σ.Nonempty ∧ ∃ w, ∀ l ∈ σ, Λ l w ≤ a}
  isRelLowerSet_faces := fun {_} hσ ↦
    ⟨hσ.1, fun _ hτ hne ↦ ⟨hne, hσ.2.imp fun _ h l hl ↦ h l (hτ hl)⟩⟩

theorem mem_dowkerComplex {Λ : L → W → ℝ} {a : ℝ} {σ : Finset L} :
    σ ∈ dowkerComplex Λ a ↔ σ.Nonempty ∧ ∃ w, ∀ l ∈ σ, Λ l w ≤ a := Iff.rfl

theorem monotone_dowkerComplex (Λ : L → W → ℝ) : Monotone (dowkerComplex Λ) :=
  fun _ _ h _ hσ ↦ ⟨hσ.1, hσ.2.imp fun _ hw l hl ↦ (hw l hl).trans h⟩

theorem isShiftSimplicial_dowker {Λ : L → W → ℝ} {Λ' : L' → W' → ℝ} {S : Set (L × L')}
    {T : Set (W × W')} (hT : ∀ w, ∃ w', (w, w') ∈ T) {ε : ℝ}
    (h : ∀ p ∈ S, ∀ q ∈ T, Λ' p.2 q.2 ≤ Λ p.1 q.1 + ε) :
    IsShiftSimplicial S (dowkerComplex Λ) (dowkerComplex Λ') ε := by
  rintro a σ ⟨-, w, hw⟩ τ hτ hy
  obtain ⟨w', hw'⟩ := hT w
  refine ⟨hτ, w', fun l' hl' ↦ ?_⟩
  obtain ⟨l, hl, hll⟩ := hy l' hl'
  exact (h _ hll _ hw').trans (add_le_add_left (hw l hl) ε)

/-- **Dowker interleaving** (Lemma 4.9 of arXiv:1207.3885): if there are correspondences between
`L`, `L'` and between `W`, `W'` such that `|Λ(l, w) - Λ'(l', w')| ≤ ε` for all corresponding pairs,
then the persistent homology modules of the Dowker complexes of `Λ` and `Λ'` are `ε`-interleaved. -/
def dowkerInterleaving {Λ : L → W → ℝ} {Λ' : L' → W' → ℝ} {S : Set (L × L')} {T : Set (W × W')}
    (hS : IsCorrespondence S) (hT : IsCorrespondence T) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ p ∈ S, ∀ q ∈ T, |Λ p.1 q.1 - Λ' p.2 q.2| ≤ ε) :
    Interleaving (persistentHomology _ (monotone_dowkerComplex Λ) C R i)
      (persistentHomology _ (monotone_dowkerComplex Λ') C R i) hε :=
  interleavingOfCorrespondence _ _ C R i hS hε
    (isShiftSimplicial_dowker hT.exists_right fun p hp q hq ↦ by
      linarith [(abs_le.1 (h p hp q hq)).1])
    (isShiftSimplicial_dowker (T := Prod.swap ⁻¹' T) hT.exists_left fun p hp q hq ↦ by
      have := (abs_le.1 (h p.swap hp q.swap hq)).2
      simp only [Prod.fst_swap, Prod.snd_swap] at this
      linarith)

/-- **Dowker duality** at one scale (arXiv:1207.3885, Remark 4.8): the Dowker complexes of `Λ` and
of its transpose are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_dowkerComplex (Λ : L → W → ℝ) (a : ℝ) :
    Nonempty (Realization (onVertices (dowkerComplex Λ a)) ≃ₕ
      Realization (onVertices (dowkerComplex (fun w l ↦ Λ l w) a))) := by
  refine TopComb.Nerve.nonempty_homotopyEquiv_dowker (fun l w ↦ Λ l w ≤ a) (fun σ ↦ ?_) fun τ ↦ ?_
  · refine mem_onVertices.trans ⟨fun h ↦ ⟨Finset.image_nonempty.1 h.1, ?_⟩, fun h ↦
      ⟨h.1.image _, h.2.elim fun w hw ↦ ⟨w, fun l hl ↦ ?_⟩⟩⟩
    · obtain ⟨⟨l, hl⟩, w, hw⟩ := h
      exact ⟨⟨w, Finset.singleton_nonempty _, l, fun w' hw' ↦ by
        rw [Finset.mem_singleton.1 hw']; exact hw l hl⟩,
        fun l' hl' ↦ hw l' (Finset.mem_image_of_mem _ hl')⟩
    · obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 hl
      exact hw l' hl'
  · refine mem_onVertices.trans ⟨fun h ↦ ⟨Finset.image_nonempty.1 h.1, ?_⟩, fun h ↦
      ⟨h.1.image _, h.2.elim fun w hw ↦ ⟨w, fun l hl ↦ ?_⟩⟩⟩
    · obtain ⟨⟨l, hl⟩, w, hw⟩ := h
      exact ⟨⟨w, Finset.singleton_nonempty _, l, fun w' hw' ↦ by
        rw [Finset.mem_singleton.1 hw']; exact hw l hl⟩,
        fun l' hl' ↦ hw l' (Finset.mem_image_of_mem _ hl')⟩
    · obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 hl
      exact hw l' hl'

end Dowker

section AmbientCech

variable {E : Type u} [PseudoMetricSpace E]

/-- The ambient Čech complex of two subsets `L`, `W` of a metric space at the scale `a`: the
nonempty finite sets `σ ⊆ L` with a `w ∈ W` at distance at most `a` from all points of `σ`. -/
abbrev ambientCechComplex (L W : Set E) : ℝ → PreAbstractSimplicialComplex L :=
  dowkerComplex fun (l : L) (w : W) ↦ dist (l : E) w

theorem isCorrespondence_diagonal (W : Type*) : IsCorrespondence {q : W × W | q.1 = q.2} :=
  ⟨fun w ↦ ⟨w, rfl⟩, fun w ↦ ⟨w, rfl⟩⟩

/-- Two sets of Hausdorff distance less than `ε`: the pairs of distance less than `ε` form a
correspondence. -/
theorem isCorrespondence_of_hausdorffEDist_lt {L L' : Set E} {ε : ℝ}
    (h : Metric.hausdorffEDist L L' < ENNReal.ofReal ε) :
    IsCorrespondence {q : L × L' | dist (q.1 : E) q.2 < ε} := by
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨l', hl', hd⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hl h
    exact ⟨⟨l', hl'⟩, by rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg] at hd⟩
  · rintro ⟨l', hl'⟩
    rw [Metric.hausdorffEDist_comm] at h
    obtain ⟨l, hl, hd⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hl' h
    rw [edist_comm, edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg] at hd
    exact ⟨⟨l, hl⟩, hd⟩

/-- **Ambient Čech interleaving** (Corollary 4.10 of arXiv:1207.3885): if the Hausdorff distance of
`L` and `L'` is less than `ε`, then the ambient Čech persistent homology modules of `(L, W)` and
`(L', W)` are `ε`-interleaved. -/
theorem nonempty_interleaving_ambientCech {L L' : Set E} (W : Set E) {ε : ℝ} (hε : 0 ≤ ε)
    (h : Metric.hausdorffEDist L L' < ENNReal.ofReal ε) :
    Nonempty (Interleaving
      (persistentHomology (ambientCechComplex L W) (monotone_dowkerComplex _) C R i)
      (persistentHomology (ambientCechComplex L' W) (monotone_dowkerComplex _) C R i) hε) := by
  refine ⟨dowkerInterleaving C R i (isCorrespondence_of_hausdorffEDist_lt h)
    (isCorrespondence_diagonal W) hε ?_⟩
  rintro ⟨l, l'⟩ hl ⟨w, w'⟩ (rfl : w = w')
  exact (abs_dist_sub_le _ _ _).trans (le_of_lt hl)

end AmbientCech

section Witness

variable {L : Type u} {W W' : Type*}

/-- The witness complex of `Λ : L × W → ℝ` at the scale `a`: the nonempty finite sets `σ ⊆ L` such
that every nonempty `τ ⊆ σ` has a witness `w ∈ W`, that is, `Λ(l, w) ≤ Λ(l', w) + a` for all `l ∈ τ`
and `l' ∈ L ∖ τ`. -/
def witnessComplex (Λ : L → W → ℝ) (a : ℝ) : PreAbstractSimplicialComplex L where
  faces := {σ | σ.Nonempty ∧ ∀ τ ⊆ σ, τ.Nonempty → ∃ w, ∀ l ∈ τ, ∀ l' ∉ τ, Λ l w ≤ Λ l' w + a}
  isRelLowerSet_faces := fun {_} hσ ↦
    ⟨hσ.1, fun _ hτ hne ↦ ⟨hne, fun ρ hρ ↦ hσ.2 ρ (hρ.trans hτ)⟩⟩

theorem monotone_witnessComplex (Λ : L → W → ℝ) : Monotone (witnessComplex Λ) :=
  fun _ _ h _ hσ ↦ ⟨hσ.1, fun τ hτ hne ↦ (hσ.2 τ hτ hne).imp fun _ hw l hl l' hl' ↦
    (hw l hl l' hl').trans (add_le_add_right h _)⟩

theorem isShiftSimplicial_witness {Λ : L → W → ℝ} {Λ' : L → W' → ℝ}
    {T : Set (W × W')} (hT : ∀ w, ∃ w', (w, w') ∈ T) {ε : ℝ}
    (h : ∀ l, ∀ q ∈ T, |Λ l q.1 - Λ' l q.2| ≤ ε / 2) :
    IsShiftSimplicial {q : L × L | q.1 = q.2} (witnessComplex Λ) (witnessComplex Λ') ε := by
  rintro a σ hσ τ hτ hy
  refine ⟨hτ, fun ρ hρ hne ↦ ?_⟩
  have hsub : ρ ⊆ σ := fun l hl ↦ by
    obtain ⟨l', hl', (rfl : l' = l)⟩ := hy l (hρ hl)
    exact hl'
  obtain ⟨w, hw⟩ := hσ.2 ρ hsub hne
  obtain ⟨w', hw'⟩ := hT w
  refine ⟨w', fun l hl l' hl' ↦ ?_⟩
  linarith [hw l hl l' hl', (abs_le.1 (h l _ hw')).1, (abs_le.1 (h l' _ hw')).2]

/-- **Witness complex interleaving** (Lemma 4.12 of arXiv:1207.3885): if a correspondence between
the sets `W`, `W'` of witnesses satisfies `2 |Λ(l, w) - Λ'(l, w')| ≤ ε` for all `l ∈ L` and all
corresponding `w`, `w'`, then the persistent homology modules of the witness complexes are
`ε`-interleaved. -/
def witnessInterleaving {Λ : L → W → ℝ} {Λ' : L → W' → ℝ} {T : Set (W × W')}
    (hT : IsCorrespondence T) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ l, ∀ q ∈ T, |Λ l q.1 - Λ' l q.2| ≤ ε / 2) :
    Interleaving (persistentHomology _ (monotone_witnessComplex Λ) C R i)
      (persistentHomology _ (monotone_witnessComplex Λ') C R i) hε :=
  interleavingOfCorrespondence _ _ C R i (S := {q : L × L | q.1 = q.2})
    ⟨fun w ↦ ⟨w, rfl⟩, fun w ↦ ⟨w, rfl⟩⟩ hε (isShiftSimplicial_witness hT.exists_right h)
    ((isShiftSimplicial_witness (T := Prod.swap ⁻¹' T) hT.exists_left fun l q hq ↦ by
      rw [abs_sub_comm]; exact h l _ hq).mono fun _ hq ↦ hq.symm)

/-- The witness complexes of a fixed set `L` and two sets `W`, `W'` of witnesses in a metric space
with `2 d_H(W, W') < ε` have `ε`-interleaved persistent homology (Corollary 4.13 of
arXiv:1207.3885). -/
theorem nonempty_interleaving_witness {E : Type u} [PseudoMetricSpace E] (L : Set E) {W W' : Set E}
    {ε : ℝ} (hε : 0 ≤ ε) (h : Metric.hausdorffEDist W W' < ENNReal.ofReal (ε / 2)) :
    Nonempty (Interleaving
      (persistentHomology _ (monotone_witnessComplex fun (l : L) (w : W) ↦ dist (l : E) w) C R i)
      (persistentHomology _ (monotone_witnessComplex fun (l : L) (w : W') ↦ dist (l : E) w) C R i)
      hε) := by
  refine ⟨witnessInterleaving C R i (isCorrespondence_of_hausdorffEDist_lt h) hε ?_⟩
  rintro l ⟨w, w'⟩ hw
  rw [dist_comm (l : E), dist_comm (l : E)]
  exact (abs_dist_sub_le _ _ _).trans (le_of_lt hw)

end Witness

section Rips

variable {X Y : Type u}

/-- The Rips complex of a function `d : X × X → ℝ`, for example a metric or a dissimilarity, at the
scale `a`: the nonempty finite sets `σ` with `d(x, y) ≤ a` for all `x, y ∈ σ`. -/
def ripsComplex (d : X → X → ℝ) (a : ℝ) : PreAbstractSimplicialComplex X where
  faces := {σ | σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, d x y ≤ a}
  isRelLowerSet_faces := fun {_} hσ ↦
    ⟨hσ.1, fun _ hτ hne ↦ ⟨hne, fun x hx y hy ↦ hσ.2 x (hτ hx) y (hτ hy)⟩⟩

theorem monotone_ripsComplex (d : X → X → ℝ) : Monotone (ripsComplex d) :=
  fun _ _ h _ hσ ↦ ⟨hσ.1, fun x hx y hy ↦ (hσ.2 x hx y hy).trans h⟩

theorem isShiftSimplicial_rips {d : X → X → ℝ} {d' : Y → Y → ℝ} {S : Set (X × Y)} {ε : ℝ}
    (h : ∀ p ∈ S, ∀ q ∈ S, d' p.2 q.2 ≤ d p.1 q.1 + ε) :
    IsShiftSimplicial S (ripsComplex d) (ripsComplex d') ε := by
  intro a σ hσ τ hτ hy
  refine ⟨hτ, fun y hy' z hz' ↦ ?_⟩
  obtain ⟨x, hx, hxy⟩ := hy y hy'
  obtain ⟨x', hx', hxy'⟩ := hy z hz'
  exact (h _ hxy _ hxy').trans (add_le_add_left (hσ.2 x hx x' hx') ε)

/-- **Rips interleaving** (Lemma 4.3 of arXiv:1207.3885) for dissimilarity functions: a
correspondence of distortion at most `ε` gives an `ε`-interleaving of the persistent homology of the
Rips complexes. No condition on the functions `d`, `d'` is needed. -/
def ripsInterleaving {d : X → X → ℝ} {d' : Y → Y → ℝ} {S : Set (X × Y)} (hS : IsCorrespondence S)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ p ∈ S, ∀ q ∈ S, |d p.1 q.1 - d' p.2 q.2| ≤ ε) :
    Interleaving (persistentHomology _ (monotone_ripsComplex d) C R i)
      (persistentHomology _ (monotone_ripsComplex d') C R i) hε :=
  interleavingOfCorrespondence _ _ C R i hS hε
    (isShiftSimplicial_rips fun p hp q hq ↦ by linarith [(abs_le.1 (h p hp q hq)).1])
    (isShiftSimplicial_rips fun p hp q hq ↦ by
      have := (abs_le.1 (h p.swap hp q.swap hq)).2
      simp only [Prod.fst_swap, Prod.snd_swap] at this
      linarith)

variable [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The Rips complex of a metric space with a function `f`, at the scale `a`: the nonempty finite
sets `σ` with `d(x, y) ≤ a` and `f(x) ≤ a` for all `x, y ∈ σ`. -/
abbrev functionRipsComplex (f : X → ℝ) : ℝ → PreAbstractSimplicialComplex X :=
  ripsComplex fun x y ↦ max (dist x y) (max (f x) (f y))

theorem mem_functionRipsComplex {f : X → ℝ} {a : ℝ} {σ : Finset X} :
    σ ∈ functionRipsComplex f a ↔
      σ.Nonempty ∧ (∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ a) ∧ ∀ x ∈ σ, f x ≤ a := by
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun x hx y hy ↦ (le_max_left _ _).trans (h x hx y hy),
    fun x hx ↦ ((le_max_left _ _).trans (le_max_right _ _)).trans (h x hx x hx)⟩,
    fun h x hx y hy ↦ ?_⟩
  exact max_le (h.1 x hx y hy) (max_le (h.2 x hx) (h.2 y hy))

/-- **Stability for metric spaces with functions**: if a correspondence between `X` and `Y` has
distortion at most `ε` and `|f(x) - g(y)| ≤ ε` for all corresponding points, then the persistent
homology modules of the Rips complexes of `(X, f)` and `(Y, g)` are `ε`-interleaved. -/
def functionRipsInterleaving {f : X → ℝ} {g : Y → ℝ} {S : Set (X × Y)} (hS : IsCorrespondence S)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ p ∈ S, ∀ q ∈ S, |dist p.1 q.1 - dist p.2 q.2| ≤ ε)
    (hfg : ∀ p ∈ S, |f p.1 - g p.2| ≤ ε) :
    Interleaving (persistentHomology (functionRipsComplex f) (monotone_ripsComplex _) C R i)
      (persistentHomology (functionRipsComplex g) (monotone_ripsComplex _) C R i) hε :=
  ripsInterleaving C R i hS hε fun p hp q hq ↦
    (abs_max_sub_max_le_max _ _ _ _).trans <| max_le (h p hp q hq) <|
      (abs_max_sub_max_le_max _ _ _ _).trans <| max_le (hfg p hp) (hfg q hq)

/-- The Rips bifiltration of a metric space with a function `f`: the nonempty finite sets `σ` with
`d(x, y) ≤ a` and `f(x) ≤ b` for all `x, y ∈ σ`. -/
def functionRipsBifiltration (f : X → ℝ) (a : ℝ × ℝ) : PreAbstractSimplicialComplex X where
  faces := {σ | σ.Nonempty ∧ (∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ a.1) ∧ ∀ x ∈ σ, f x ≤ a.2}
  isRelLowerSet_faces := fun {_} hσ ↦
    ⟨hσ.1, fun _ hτ hne ↦ ⟨hne, fun x hx y hy ↦ hσ.2.1 x (hτ hx) y (hτ hy),
      fun x hx ↦ hσ.2.2 x (hτ hx)⟩⟩

theorem monotone_functionRipsBifiltration (f : X → ℝ) : Monotone (functionRipsBifiltration f) :=
  fun _ _ h _ hσ ↦ ⟨hσ.1, fun x hx y hy ↦ (hσ.2.1 x hx y hy).trans h.1,
    fun x hx ↦ (hσ.2.2 x hx).trans h.2⟩

theorem isShiftSimplicial_functionRipsBifiltration {f : X → ℝ} {g : Y → ℝ} {S : Set (X × Y)}
    {v : ℝ × ℝ} (h : ∀ p ∈ S, ∀ q ∈ S, dist p.2 q.2 ≤ dist p.1 q.1 + v.1)
    (hfg : ∀ p ∈ S, g p.2 ≤ f p.1 + v.2) :
    IsShiftSimplicial S (functionRipsBifiltration f) (functionRipsBifiltration g) v := by
  intro a σ hσ τ hτ hy
  refine ⟨hτ, fun y hy' z hz' ↦ ?_, fun y hy' ↦ ?_⟩ <;> obtain ⟨x, hx, hxy⟩ := hy y hy'
  · obtain ⟨x', hx', hxy'⟩ := hy z hz'
    exact (h _ hxy _ hxy').trans (add_le_add_left (hσ.2.1 x hx x' hx') _)
  · exact (hfg _ hxy).trans (add_le_add_left (hσ.2.2 x hx) _)

/-- The two-parameter version of `functionRipsInterleaving`: a correspondence of distortion at most
`δ` with `|f(x) - g(y)| ≤ ε` for all corresponding points gives a `(δ, ε)`-interleaving of the
persistent homology of the Rips bifiltrations. -/
def functionRipsBifiltrationInterleaving {f : X → ℝ} {g : Y → ℝ} {S : Set (X × Y)}
    (hS : IsCorrespondence S) {δ ε : ℝ} (hδε : (0 : ℝ × ℝ) ≤ (δ, ε))
    (h : ∀ p ∈ S, ∀ q ∈ S, |dist p.1 q.1 - dist p.2 q.2| ≤ δ)
    (hfg : ∀ p ∈ S, |f p.1 - g p.2| ≤ ε) :
    Interleaving (persistentHomology _ (monotone_functionRipsBifiltration f) C R i)
      (persistentHomology _ (monotone_functionRipsBifiltration g) C R i) hδε :=
  interleavingOfCorrespondence _ _ C R i hS hδε
    (isShiftSimplicial_functionRipsBifiltration
      (fun p hp q hq ↦ by dsimp only; linarith [(abs_le.1 (h p hp q hq)).1])
      fun p hp ↦ by dsimp only; linarith [(abs_le.1 (hfg p hp)).1])
    (isShiftSimplicial_functionRipsBifiltration
      (fun p hp q hq ↦ by
        have := (abs_le.1 (h p.swap hp q.swap hq)).2
        simp only [Prod.fst_swap, Prod.snd_swap] at this ⊢
        linarith)
      fun p hp ↦ by
        have := (abs_le.1 (hfg p.swap hp)).2
        simp only [Prod.fst_swap, Prod.snd_swap] at this ⊢
        linarith)

end Rips

end TopComb.Persistence
