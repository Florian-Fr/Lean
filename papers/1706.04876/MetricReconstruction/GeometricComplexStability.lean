module

public import MetricReconstruction.RealPersistence
public import TopComb.Persistence.GeometricComplexes

import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic

@[expose] public section

/-!
# Persistence diagrams of Dowker, ambient Čech, witness and Rips filtrations

Persistent homology with coefficients in a field `k` of the filtrations of
`TopComb.Persistence.GeometricComplexes`: finiteness conditions that imply q-tameness, and the
resulting bounds for the bottleneck distance of the persistence diagrams.

* `isQTameReal_dowker`: the Dowker filtration of `Λ : L × W → ℝ` is q-tame if the functions
  `Λ(l, ·)` form a totally bounded set in the supremum distance. `isQTameReal_dowker_swap` is the
  same with the roles of `L` and `W` exchanged.
* `isQTameReal_ambientCech`: the ambient Čech filtration of `(L, W)` is q-tame if `L` or `W` is
  totally bounded.
* `ambientCech_bottleneckDistance_le`: the bottleneck distance of the diagrams of `(L, W)` and
  `(L', W)` is at most the Hausdorff distance of `L` and `L'`.
* `witness_bottleneckDistance_le`: the analogous bound for witness complexes with a finite set `L`
  and varying witnesses.
* `isQTameReal_functionRips`, `functionRips_bottleneckDistance_le`: Rips filtrations of totally
  bounded metric spaces with a uniformly continuous function.

All diagrams are those of the modules restricted to the scales above an arbitrary real number `c`,
see `restrictScale`; the modules of ambient Čech and Rips filtrations vanish at negative scales.

The first four results are Section 5.1 of F. Chazal, V. de Silva, S. Oudot, *Persistence stability
for geometric complexes*, Geom. Dedicata 173 (2014), 193–214, arXiv:1207.3885. The last two belong
to F. Chazal, D. Cohen-Steiner, L. Guibas, F. Mémoli, S. Oudot, *Gromov–Hausdorff stable signatures
for shapes using persistence*, Comput. Graph. Forum 28 (2009), 1393–1403. -/

noncomputable section

open CategoryTheory PaperLib.CategoryTheory TopComb.Persistence AlgebraicTopology Metric Set
open AbstractSimplicialComplex (Realization)
open scoped ENNReal ContinuousMap

namespace MetricReconstruction

universe u

variable (k : Type u) [Field k] (i : ℕ)

/-- Persistent homology of a filtered simplicial complex with coefficients in the field `k`. -/
abbrev fieldPersistentHomology {X : Type u} (K : ℝ → PreAbstractSimplicialComplex X)
    (hK : Monotone K) : ℝ ⥤ ModuleCat.{u} k :=
  persistentHomology K hK (ModuleCat.{u} k) (ModuleCat.of k k) i

/-- A real-indexed family of bounds gives a bound by an extended distance. -/
theorem le_of_forall_lt_ofReal {b x : ℝ≥0∞} (h : ∀ ε : ℝ, 0 ≤ ε → x < ENNReal.ofReal ε →
    b ≤ ENNReal.ofReal ε) : b ≤ x := by
  refine le_of_forall_gt fun a ha ↦ ?_
  obtain ⟨a', ha', ha''⟩ := exists_between ha
  have hne : a' ≠ ⊤ := ha''.ne_top
  rw [← ENNReal.ofReal_toReal hne] at ha'
  exact (h _ ENNReal.toReal_nonneg ha').trans_lt (by rwa [ENNReal.ofReal_toReal hne])

section Finite

variable {X : Type u}

theorem finite_homology_onVertices [Finite X] (K : PreAbstractSimplicialComplex X) :
    Module.Finite k (((singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)).obj
      (TopCat.of (Realization (onVertices K)))) := by
  have : Finite (TauCeti.SetLike.Face (onVertices K)) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  exact TauCeti.finite_singularHomology_of_finiteCWType _ (ModuleCat.of k k) i

/-- A filtration of complexes on finitely many vertices has finite-dimensional homology. -/
theorem finite_fieldPersistentHomology [Finite X] {K : ℝ → PreAbstractSimplicialComplex X}
    (hK : Monotone K) (a : ℝ) : Module.Finite k ((fieldPersistentHomology k i K hK).obj a) :=
  finite_homology_onVertices k i (K a)

end Finite

section Dowker

variable {L : Type u} {W : Type u}

/-- The homology of a Dowker complex is finite-dimensional if one of the two sets is finite. -/
theorem finite_dowker_of_finite_right [Finite W] (Λ : L → W → ℝ) (a : ℝ) :
    Module.Finite k ((fieldPersistentHomology k i _ (monotone_dowkerComplex Λ)).obj a) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_dowkerComplex Λ a
  have := finite_homology_onVertices k i (dowkerComplex (fun w l ↦ Λ l w) a)
  exact Module.Finite.equiv (e.singularHomologyIso (ModuleCat.of k k) i).symm.toLinearEquiv

private theorem isCorrespondence_net {A : Type*} {F : Set A} {r : A → A → Prop} (hr : ∀ a, r a a)
    (h : ∀ a, ∃ b ∈ F, r a b) : IsCorrespondence {q : A × F | r q.1 q.2} :=
  ⟨fun a ↦ let ⟨b, hb, hab⟩ := h a; ⟨⟨b, hb⟩, hab⟩, fun b ↦ ⟨b, hr b⟩⟩

private theorem isCorrespondence_eq (A : Type*) : IsCorrespondence {q : A × A | q.1 = q.2} :=
  ⟨fun a ↦ ⟨a, rfl⟩, fun a ↦ ⟨a, rfl⟩⟩

/-- **Tameness of Dowker filtrations** (Proposition 5.7 of arXiv:1207.3885): if the functions
`Λ(l, ·)`, `l ∈ L`, form a totally bounded set in the supremum distance, then the persistent
homology of the Dowker filtration is q-tame. -/
theorem isQTameReal_dowker (Λ : L → W → ℝ)
    (h : ∀ ε > 0, ∃ F : Set L, F.Finite ∧ ∀ l, ∃ l' ∈ F, ∀ w, |Λ l w - Λ l' w| ≤ ε) :
    IsQTameReal (fieldPersistentHomology k i _ (monotone_dowkerComplex Λ)) := by
  refine isQTameReal_of_forall_interleaving fun ε hε ↦ ?_
  obtain ⟨F, hF, hnet⟩ := h ε hε
  have : Finite F := hF.to_subtype
  refine ⟨_, finite_fieldPersistentHomology k i (monotone_dowkerComplex fun (l : F) w ↦ Λ l w),
    ⟨dowkerInterleaving _ _ i (isCorrespondence_net (r := fun l l' ↦ ∀ w, |Λ l w - Λ l' w| ≤ ε)
      (fun l w ↦ by simpa using hε.le) hnet) (isCorrespondence_eq W) hε.le ?_⟩⟩
  rintro p hp ⟨w, w'⟩ (rfl : w = w')
  exact hp w

/-- `isQTameReal_dowker` with the roles of the two sets exchanged (Remark 5.8 of
arXiv:1207.3885). -/
theorem isQTameReal_dowker_swap (Λ : L → W → ℝ)
    (h : ∀ ε > 0, ∃ F : Set W, F.Finite ∧ ∀ w, ∃ w' ∈ F, ∀ l, |Λ l w - Λ l w'| ≤ ε) :
    IsQTameReal (fieldPersistentHomology k i _ (monotone_dowkerComplex Λ)) := by
  refine isQTameReal_of_forall_interleaving fun ε hε ↦ ?_
  obtain ⟨F, hF, hnet⟩ := h ε hε
  have : Finite F := hF.to_subtype
  refine ⟨_, finite_dowker_of_finite_right k i (fun l (w : F) ↦ Λ l w),
    ⟨dowkerInterleaving _ _ i (isCorrespondence_eq L)
      (isCorrespondence_net (r := fun w w' ↦ ∀ l, |Λ l w - Λ l w'| ≤ ε)
        (fun l w ↦ by simpa using hε.le) hnet) hε.le ?_⟩⟩
  rintro ⟨l, l'⟩ (rfl : l = l') q hq
  exact hq l

/-- The bottleneck distance for two Dowker filtrations with q-tame persistent homology is at most
the distortion of a pair of correspondences. -/
theorem dowker_bottleneckDistance_le {L' W' : Type u} {Λ : L → W → ℝ} {Λ' : L' → W' → ℝ}
    (hΛ : IsQTameReal (fieldPersistentHomology k i _ (monotone_dowkerComplex Λ)))
    (hΛ' : IsQTameReal (fieldPersistentHomology k i _ (monotone_dowkerComplex Λ')))
    {S : Set (L × L')} {T : Set (W × W')} (hS : IsCorrespondence S) (hT : IsCorrespondence T)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ p ∈ S, ∀ q ∈ T, |Λ p.1 q.1 - Λ' p.2 q.2| ≤ ε) (c : ℝ) :
    persistenceBottleneckDistance
      (persistenceDiagramBar
        (restrictScale (fieldPersistentHomology k i _ (monotone_dowkerComplex Λ)) c))
      (persistenceDiagramBar
        (restrictScale (fieldPersistentHomology k i _ (monotone_dowkerComplex Λ')) c)) ≤
      ENNReal.ofReal ε :=
  persistenceBottleneckDistance_restrictScale_le hΛ hΛ' hε ⟨dowkerInterleaving _ _ i hS hT hε h⟩ c

end Dowker

section AmbientCech

variable {E : Type u} [PseudoMetricSpace E]

private theorem exists_net {A : Set E} (hA : TotallyBounded A) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Set A, F.Finite ∧ ∀ a : A, ∃ b ∈ F, dist (a : E) b < ε := by
  obtain ⟨t, ht, hfin, hcov⟩ := finite_approx_of_totallyBounded hA ε hε
  refine ⟨Subtype.val ⁻¹' t, hfin.preimage Subtype.val_injective.injOn, fun a ↦ ?_⟩
  obtain ⟨y, hy, hay⟩ := mem_iUnion₂.1 (hcov a.2)
  exact ⟨⟨y, ht hy⟩, hy, hay⟩

/-- **Tameness of ambient Čech filtrations** (Proposition 5.4 of arXiv:1207.3885): if `L` or `W` is
totally bounded, then the persistent homology of the ambient Čech filtration of `(L, W)` is q-tame.
-/
theorem isQTameReal_ambientCech {L W : Set E} (h : TotallyBounded L ∨ TotallyBounded W) :
    IsQTameReal (fieldPersistentHomology k i (ambientCechComplex L W)
      (monotone_dowkerComplex _)) := by
  rcases h with h | h
  · refine isQTameReal_dowker k i _ fun ε hε ↦ ?_
    obtain ⟨F, hF, hnet⟩ := exists_net h hε
    exact ⟨F, hF, fun l ↦ (hnet l).imp fun l' hl' ↦ ⟨hl'.1, fun w ↦
      (abs_dist_sub_le _ _ _).trans hl'.2.le⟩⟩
  · refine isQTameReal_dowker_swap k i _ fun ε hε ↦ ?_
    obtain ⟨F, hF, hnet⟩ := exists_net h hε
    refine ⟨F, hF, fun w ↦ (hnet w).imp fun w' hw' ↦ ⟨hw'.1, fun l ↦ ?_⟩⟩
    rw [dist_comm (l : E), dist_comm (l : E)]
    exact (abs_dist_sub_le _ _ _).trans hw'.2.le

/-- **Stability of ambient Čech diagrams** (Theorem 5.6 of arXiv:1207.3885): if `L` and `L'` are
totally bounded, or `W` is totally bounded, then the bottleneck distance of the persistence diagrams
of the ambient Čech filtrations of `(L, W)` and `(L', W)` is at most the Hausdorff distance of `L`
and `L'`. -/
theorem ambientCech_bottleneckDistance_le {L L' W : Set E}
    (h : TotallyBounded L ∧ TotallyBounded L' ∨ TotallyBounded W) (c : ℝ) :
    persistenceBottleneckDistance
      (persistenceDiagramBar (restrictScale
        (fieldPersistentHomology k i (ambientCechComplex L W) (monotone_dowkerComplex _)) c))
      (persistenceDiagramBar (restrictScale
        (fieldPersistentHomology k i (ambientCechComplex L' W) (monotone_dowkerComplex _)) c)) ≤
      hausdorffEDist L L' :=
  le_of_forall_lt_ofReal fun _ hε hlt ↦ persistenceBottleneckDistance_restrictScale_le
    (isQTameReal_ambientCech k i (h.imp_left And.left))
    (isQTameReal_ambientCech k i (h.imp_left And.right)) hε
    (nonempty_interleaving_ambientCech _ _ i W hε hlt) c

/-- For a finite set `L` in a metric space and two sets `W`, `W'` of witnesses, the bottleneck
distance of the persistence diagrams of the witness filtrations is at most twice the Hausdorff
distance of `W` and `W'` (a consequence of Corollary 4.13 of arXiv:1207.3885). -/
theorem witness_bottleneckDistance_le (L : Set E) [Finite L] {W W' : Set E} (c : ℝ) :
    persistenceBottleneckDistance
      (persistenceDiagramBar (restrictScale (fieldPersistentHomology k i _
        (monotone_witnessComplex fun (l : L) (w : W) ↦ dist (l : E) w)) c))
      (persistenceDiagramBar (restrictScale (fieldPersistentHomology k i _
        (monotone_witnessComplex fun (l : L) (w : W') ↦ dist (l : E) w)) c)) ≤
      2 * hausdorffEDist W W' := by
  refine le_of_forall_lt_ofReal fun _ hε hlt ↦ persistenceBottleneckDistance_restrictScale_le
    (isQTameReal_of_finite (finite_fieldPersistentHomology k i _))
    (isQTameReal_of_finite (finite_fieldPersistentHomology k i _)) hε
    (nonempty_interleaving_witness _ _ i L hε ?_) c
  rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat,
    ENNReal.lt_div_iff_mul_lt (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]
  exact hlt

end AmbientCech

section Rips

variable {X Y : Type u} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The persistent homology of the Rips filtration of a totally bounded metric space with a
uniformly continuous function is q-tame. -/
theorem isQTameReal_functionRips (hX : TotallyBounded (univ : Set X)) {f : X → ℝ}
    (hf : UniformContinuous f) :
    IsQTameReal (fieldPersistentHomology k i (functionRipsComplex f) (monotone_ripsComplex _)) := by
  refine isQTameReal_of_forall_interleaving fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuous_iff.1 hf ε hε
  obtain ⟨F, -, hF, hcov⟩ := finite_approx_of_totallyBounded hX (min δ (ε / 2)) (by positivity)
  have : Finite F := hF.to_subtype
  have hnet (x : X) : ∃ y ∈ F, dist x y < min δ (ε / 2) := by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov (mem_univ x))
    exact ⟨y, hy, hxy⟩
  refine ⟨_, finite_fieldPersistentHomology k i (monotone_ripsComplex _),
    ⟨functionRipsInterleaving _ _ i (g := fun y : F ↦ f y)
      (isCorrespondence_net (r := fun x y ↦ dist x y < min δ (ε / 2))
        (fun x ↦ by rw [dist_self]; positivity) hnet) hε.le (fun p hp q hq ↦ ?_) fun p hp ↦ ?_⟩⟩
  · have h1 : dist p.1 (p.2 : X) < ε / 2 := hp.trans_le (min_le_right _ _)
    have h2 : dist q.1 (q.2 : X) < ε / 2 := hq.trans_le (min_le_right _ _)
    have h3 := dist_dist_dist_le p.1 q.1 (p.2 : X) (q.2 : X)
    rw [Real.dist_eq] at h3
    exact h3.trans (by linarith)
  · exact (hfδ (hp.trans_le (min_le_left _ _))).le

/-- **Stability of the diagrams of metric spaces with functions**: let `f`, `g` be uniformly
continuous functions on totally bounded metric spaces `X`, `Y`, for example arbitrary functions on
finite metric spaces. If there is a correspondence of distortion at most `ε` such that
`|f(x) - g(y)| ≤ ε` for all corresponding points, then the diagrams of the Rips filtrations of
`(X, f)` and `(Y, g)` have bottleneck distance at most `ε`. -/
theorem functionRips_bottleneckDistance_le (hX : TotallyBounded (univ : Set X))
    (hY : TotallyBounded (univ : Set Y)) {f : X → ℝ} {g : Y → ℝ} (hf : UniformContinuous f)
    (hg : UniformContinuous g) {S : Set (X × Y)} (hS : IsCorrespondence S) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ p ∈ S, ∀ q ∈ S, |dist p.1 q.1 - dist p.2 q.2| ≤ ε) (hfg : ∀ p ∈ S, |f p.1 - g p.2| ≤ ε)
    (c : ℝ) :
    persistenceBottleneckDistance
      (persistenceDiagramBar (restrictScale
        (fieldPersistentHomology k i (functionRipsComplex f) (monotone_ripsComplex _)) c))
      (persistenceDiagramBar (restrictScale
        (fieldPersistentHomology k i (functionRipsComplex g) (monotone_ripsComplex _)) c)) ≤
      ENNReal.ofReal ε :=
  persistenceBottleneckDistance_restrictScale_le (isQTameReal_functionRips k i hX hf)
    (isQTameReal_functionRips k i hY hg) hε ⟨functionRipsInterleaving _ _ i hS hε h hfg⟩ c

end Rips

end MetricReconstruction
