module

public import TopComb.Manifold.OneManifoldCharts
public import TopComb.Manifold.WithBoundary
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Order.Interval.Set.IsoIoo

/-!
# The classification of one-dimensional manifolds with boundary

A connected, Hausdorff, second countable space which is a manifold with boundary of dimension one
(`TopComb.IsManifoldWithBoundaryOfDim X 0`) is homeomorphic to `[0, 1]`, the circle, `[0, ∞)` or
`ℝ`, and the homeomorphism sends the boundary to the endpoints of the model.

The proof glues charts. First, a connected Hausdorff second countable space `Y` in which every
point lies in the target of an arc (an open partial homeomorphism of `ℝ` with source a bounded
open interval) is homeomorphic to `ℝ` or to the circle
(`TopComb.OneManifold.nonempty_homeomorph_real_or_circle`). Countably many arcs cover `Y`;
starting from one of them, the two-chart lemma `TopComb.OneManifold.exists_glue` extends the
current arc by the first arc of the cover which meets its target without lying in it, unless `Y`
is a circle. The parameter intervals stay in a fixed bounded interval, the arcs extend each other,
and by the pigeonhole principle every arc of the cover is eventually absorbed, so the union of the
targets is open and closed. The union of the arcs is then an arc whose target is all of `Y`.

For a manifold with boundary `X`, the interior `X \ ∂X` is such a space `Y`, and it is connected
because each boundary point has a neighbourhood `[0, ε)` whose punctured part lies in the
interior. If the interior is a circle it is compact, hence all of `X`. If it is `ℝ`, a boundary
point `p` with chart `[0, ε)` is attached at one end of `ℝ`: the reading of the punctured chart in
`ℝ` is monotone, and a finite limit `L` would give `p = L` by uniqueness of limits. Distinct
boundary points are attached at distinct ends, which gives `[0, ∞)` or `[0, 1]`.

## Main results

* `TopComb.OneManifold.nonempty_homeomorph_real_or_circle`: the boundaryless form.
* `TopComb.classification_oneManifold`: the classification, with the boundary.
* `TopComb.classification_oneManifold_of_compactSpace` and
  `TopComb.classification_oneManifold_of_noncompactSpace`: the compact and the noncompact cases.

## References

* J. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  Appendix (classifying 1-manifolds).
* D. Gale, *The classification of 1-manifolds: a take-home exam*, Amer. Math. Monthly 94 (1987),
  170–175.
-/

@[expose] public section

open Set Filter Topology

namespace TopComb

namespace OneManifold

/-! ### Open intervals -/

/-- A bounded open interval is homeomorphic to `ℝ`. -/
noncomputable def iooHomeomorphReal {a b : ℝ} (hab : a < b) : Ioo a b ≃ₜ ℝ :=
  have hba : 0 < b - a := by linarith
  ({ toFun := fun t => ⟨(2 * t - a - b) / (b - a), by
        constructor
        · rw [lt_div_iff₀ hba]; linarith [t.2.1]
        · rw [div_lt_iff₀ hba]; linarith [t.2.2]⟩
     invFun := fun s => ⟨a + (s + 1) * (b - a) / 2, by
        constructor
        · nlinarith [s.2.1]
        · nlinarith [s.2.2]⟩
     left_inv := fun t => by
        apply Subtype.ext
        simp only
        field_simp
        ring
     right_inv := fun s => by
        apply Subtype.ext
        simp only
        field_simp
        ring
     continuous_toFun := by fun_prop
     continuous_invFun := by fun_prop } : Ioo a b ≃ₜ Ioo (-1 : ℝ) 1).trans
    (orderIsoIooNegOneOne ℝ).symm.toHomeomorph

/-! ### Arcs with their parameter intervals -/

variable {Y : Type*} [TopologicalSpace Y]

/-- An arc of `Y` together with its interval of parameters. -/
structure Arc (Y : Type*) [TopologicalSpace Y] where
  /-- The open partial homeomorphism. -/
  toOPH : OpenPartialHomeomorph ℝ Y
  /-- The lower end of the interval of parameters. -/
  a : ℝ
  /-- The upper end of the interval of parameters. -/
  b : ℝ
  lt : a < b
  source_eq : toOPH.source = Ioo a b

/-- The arc `B` extends the arc `A`: its interval contains that of `A`, and it agrees with `A`
there. -/
def Arc.Extends (A B : Arc Y) : Prop :=
  B.a ≤ A.a ∧ A.b ≤ B.b ∧ EqOn B.toOPH A.toOPH (Ioo A.a A.b)

/-- Every arc extends itself. -/
theorem Arc.Extends.refl (A : Arc Y) : A.Extends A := ⟨le_rfl, le_rfl, fun _ _ => rfl⟩

/-- Extension of arcs is transitive. -/
theorem Arc.Extends.trans {A B C : Arc Y} (h₁ : A.Extends B) (h₂ : B.Extends C) :
    A.Extends C :=
  ⟨h₂.1.trans h₁.1, h₁.2.1.trans h₂.2.1, fun _ ht =>
    (h₂.2.2 ⟨h₁.1.trans_lt ht.1, ht.2.trans_le h₁.2.1⟩).trans (h₁.2.2 ht)⟩

/-- The target of an arc lies in the target of every extension. -/
theorem Arc.Extends.target_subset {A B : Arc Y} (h : A.Extends B) :
    A.toOPH.target ⊆ B.toOPH.target := by
  intro y hy
  obtain ⟨t, ht, rfl⟩ := (A.toOPH.image_source_eq_target ▸ hy : y ∈ A.toOPH '' A.toOPH.source)
  rw [A.source_eq] at ht
  rw [← h.2.2 ht]
  exact B.toOPH.map_source (B.source_eq ▸ ⟨h.1.trans_lt ht.1, ht.2.trans_le h.2.1⟩)

/-- **One gluing step.** Unless `Y` is a circle, an arc whose target meets the target of a second
arc extends, within prescribed bounds, to an arc whose target contains both. -/
theorem exists_step [T2Space Y] [ConnectedSpace Y] (hc : ¬ Nonempty (Y ≃ₜ Circle)) (A : Arc Y)
    {ψ : OpenPartialHomeomorph ℝ Y} {k₁ k₂ : ℝ} (hψ : ψ.source = Ioo k₁ k₂)
    (hmeet : (A.toOPH.target ∩ ψ.target).Nonempty) {L R : ℝ} (hL : L < A.a) (hR : A.b < R) :
    ∃ B : Arc Y, A.Extends B ∧ (A.a + L) / 2 < B.a ∧ B.b < (A.b + R) / 2 ∧
      B.toOPH.target = A.toOPH.target ∪ ψ.target := by
  rcases exists_glue A.source_eq hψ A.lt hmeet (A := (A.a + L) / 2) (B := (A.b + R) / 2)
    (by linarith) (by linarith) with h | ⟨φ', a', b', h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  · exact absurd h hc
  · exact ⟨⟨φ', a', b', by linarith [A.lt], h₅⟩, ⟨h₂, h₃, h₆⟩, h₁, h₄, h₇⟩

/-- **Connected one-manifolds without boundary.** A connected, Hausdorff, second countable space
in which every point lies in the target of an arc is homeomorphic to `ℝ` or to the circle. -/
theorem nonempty_homeomorph_real_or_circle [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y]
    (hY : ∀ y : Y, ∃ (ψ : OpenPartialHomeomorph ℝ Y) (k₁ k₂ : ℝ), ψ.source = Ioo k₁ k₂ ∧
      y ∈ ψ.target) :
    Nonempty (Y ≃ₜ ℝ) ∨ Nonempty (Y ≃ₜ Circle) := by
  classical
  by_cases hc : Nonempty (Y ≃ₜ Circle)
  · exact Or.inr hc
  refine Or.inl ?_
  choose ψ k₁ k₂ hsrc hmem using hY
  obtain ⟨S, hS, hcov⟩ := TopologicalSpace.countable_cover_nhds fun y =>
    (ψ y).open_target.mem_nhds (hmem y)
  obtain ⟨y₀⟩ : Nonempty Y := inferInstance
  have hSne : S.Nonempty := by
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (hcov ▸ mem_univ y₀ : y₀ ∈ ⋃ y ∈ S, (ψ y).target)
    exact ⟨y, hy⟩
  obtain ⟨e, rfl⟩ := hS.exists_eq_range hSne
  set U : ℕ → Set Y := fun n => (ψ (e n)).target with hUdef
  have hUcov : ∀ y, ∃ n, y ∈ U n := fun y => by
    obtain ⟨_, ⟨n, rfl⟩, hy⟩ := mem_iUnion₂.1 (hcov ▸ mem_univ y : y ∈ ⋃ x ∈ range e, _)
    exact ⟨n, hy⟩
  have hk : ∀ y, k₁ y < k₂ y := fun y => by
    have := (ψ y).map_target (hmem y)
    rw [hsrc] at this
    exact this.1.trans this.2
  let A₀ : Arc Y := ⟨ψ (e 0), k₁ (e 0), k₂ (e 0), hk _, hsrc _⟩
  set L := A₀.a - 1 with hL
  set R := A₀.b + 1 with hR
  let P : Arc Y → ℕ → Prop := fun A n =>
    (A.toOPH.target ∩ U n).Nonempty ∧ ¬ U n ⊆ A.toOPH.target
  let step : Arc Y → Arc Y := fun A =>
    if h : (∃ n, P A n) ∧ L < A.a ∧ A.b < R then
      (exists_step hc A (hsrc _) (Nat.find_spec h.1).1 h.2.1 h.2.2).choose
    else A
  have hstep : ∀ A : Arc Y, L < A.a → A.b < R →
      A.Extends (step A) ∧ L < (step A).a ∧ (step A).b < R ∧
        ∀ h : ∃ n, P A n, U (Nat.find h) ⊆ (step A).toOPH.target := by
    intro A hLA hAR
    by_cases h : ∃ n, P A n
    · have hc' : (∃ n, P A n) ∧ L < A.a ∧ A.b < R := ⟨h, hLA, hAR⟩
      have hspec := (exists_step hc A (hsrc _) (Nat.find_spec h).1 hLA hAR).choose_spec
      have hsA : step A = (exists_step hc A (hsrc _) (Nat.find_spec h).1 hLA hAR).choose :=
        dite_eq_left_of_eq_true (eq_true hc')
      rw [hsA]
      refine ⟨hspec.1, by linarith [hspec.2.1], by linarith [hspec.2.2.1], fun h' => ?_⟩
      rw [hspec.2.2.2]
      exact subset_union_right
    · have hsA : step A = A := dite_eq_right_of_eq_false (eq_false fun h' => h h'.1)
      rw [hsA]
      exact ⟨Arc.Extends.refl A, hLA, hAR, fun h' => absurd h' h⟩
  let seq : ℕ → Arc Y := fun k => step^[k] A₀
  have hseq : ∀ k, seq (k + 1) = step (seq k) := fun k =>
    Function.iterate_succ_apply' step k A₀
  have hbounds : ∀ k, L < (seq k).a ∧ (seq k).b < R := by
    intro k
    induction k with
    | zero => exact ⟨by simp [seq, L], by simp [seq, R]⟩
    | succ k ih =>
      rw [hseq]
      exact ⟨(hstep _ ih.1 ih.2).2.1, (hstep _ ih.1 ih.2).2.2.1⟩
  have hext : ∀ k, (seq k).Extends (seq (k + 1)) := fun k => by
    rw [hseq]
    exact (hstep _ (hbounds k).1 (hbounds k).2).1
  have hext' : ∀ k k', k ≤ k' → (seq k).Extends (seq k') := by
    intro k k' hkk'
    induction k', hkk' using Nat.le_induction with
    | base => exact Arc.Extends.refl _
    | succ k' _ ih => exact ih.trans (hext k')
  have hstepU : ∀ k (h : ∃ n, P (seq k) n), U (Nat.find h) ⊆ (seq (k + 1)).toOPH.target :=
    fun k h => by
      rw [hseq]
      exact (hstep _ (hbounds k).1 (hbounds k).2).2.2.2 h
  -- Every point lies in the target of some arc of the sequence.
  have hcover : ∀ y, ∃ k, y ∈ (seq k).toOPH.target := by
    set Ω := ⋃ k, (seq k).toOPH.target
    have hΩo : IsOpen Ω := isOpen_iUnion fun k => (seq k).toOPH.open_target
    have hΩc : IsClosed Ω := by
      refine isClosed_of_closure_subset fun y hy => ?_
      obtain ⟨m, hm⟩ := hUcov y
      obtain ⟨z, hzU, hzΩ⟩ := mem_closure_iff.1 hy (U m) (ψ (e m)).open_target hm
      obtain ⟨k₀, hk₀⟩ := mem_iUnion.1 hzΩ
      suffices ∃ k, U m ⊆ (seq k).toOPH.target by
        obtain ⟨k, hk⟩ := this
        exact mem_iUnion.2 ⟨k, hk hm⟩
      by_contra hno
      simp only [not_exists] at hno
      have hP : ∀ i, ∃ n, P (seq (k₀ + i)) n := fun i =>
        ⟨m, ⟨z, (hext' k₀ (k₀ + i) (Nat.le_add_right _ _)).target_subset hk₀, hzU⟩, hno _⟩
      let idx : ℕ → ℕ := fun i => Nat.find (hP i)
      have hidx_le : ∀ i, idx i ≤ m := fun i => Nat.find_min' (hP i)
        ⟨⟨z, (hext' k₀ (k₀ + i) (Nat.le_add_right _ _)).target_subset hk₀, hzU⟩, hno _⟩
      have hidx_ne : ∀ i j, i < j → idx i ≠ idx j := by
        intro i j hij heq
        have h₁ : U (idx i) ⊆ (seq (k₀ + j)).toOPH.target :=
          (hstepU (k₀ + i) (hP i)).trans (hext' _ _ (by omega)).target_subset
        have h₂ : U (idx j) ⊆ (seq (k₀ + j)).toOPH.target := heq ▸ h₁
        exact (Nat.find_spec (hP j)).2 h₂
      have hinj : Function.Injective fun i : Fin (m + 2) =>
          (⟨idx i, Nat.lt_succ_of_le (hidx_le i)⟩ : Fin (m + 1)) := by
        intro i j hij
        have hij' : idx i = idx j := congrArg Fin.val hij
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
        · exact hidx_ne _ _ h hij'
        · exact hidx_ne _ _ h hij'.symm
      have := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin] at this
      omega
    have hΩ : Ω = univ := IsClopen.eq_univ ⟨hΩc, hΩo⟩
      ⟨e 0, mem_iUnion.2 ⟨0, hmem (e 0)⟩⟩
    exact fun y => mem_iUnion.1 (show y ∈ Ω by rw [hΩ]; trivial)
  -- The union of the arcs.
  set a : ℕ → ℝ := fun k => (seq k).a
  set b : ℕ → ℝ := fun k => (seq k).b
  have ha : Antitone a := antitone_nat_of_succ_le fun k => (hext k).1
  have hb : Monotone b := monotone_nat_of_le_succ fun k => (hext k).2.1
  have hbddA : BddBelow (range a) := ⟨L, by rintro _ ⟨k, rfl⟩; exact (hbounds k).1.le⟩
  have hbddB : BddAbove (range b) := ⟨R, by rintro _ ⟨k, rfl⟩; exact (hbounds k).2.le⟩
  set a' := ⨅ k, a k
  set b' := ⨆ k, b k
  have hJsub : ∀ k, Ioo (a k) (b k) ⊆ Ioo a' b' := fun k t ht =>
    ⟨(ciInf_le hbddA k).trans_lt ht.1, ht.2.trans_le (le_ciSup hbddB k)⟩
  have hJmono : ∀ k k', k ≤ k' → Ioo (a k) (b k) ⊆ Ioo (a k') (b k') := fun k k' h t ht =>
    ⟨(ha h).trans_lt ht.1, ht.2.trans_le (hb h)⟩
  have hJcov : ∀ t ∈ Ioo a' b', ∃ k, t ∈ Ioo (a k) (b k) := by
    intro t ht
    obtain ⟨i, hi⟩ := exists_lt_of_ciInf_lt ht.1
    obtain ⟨j, hj⟩ := exists_lt_of_lt_ciSup ht.2
    exact ⟨max i j, (ha (le_max_left i j)).trans_lt hi, hj.trans_le (hb (le_max_right i j))⟩
  have hsrcK : ∀ k, (seq k).toOPH.source = Ioo (a k) (b k) := fun k => (seq k).source_eq
  let kOf : ℝ → ℕ := fun t => if h : ∃ k, t ∈ Ioo (a k) (b k) then Nat.find h else 0
  let F : ℝ → Y := fun t => (seq (kOf t)).toOPH t
  have hF : ∀ k, ∀ t ∈ Ioo (a k) (b k), F t = (seq k).toOPH t := by
    intro k t ht
    have h : ∃ k, t ∈ Ioo (a k) (b k) := ⟨k, ht⟩
    have hk : kOf t = Nat.find h := dite_eq_left_of_eq_true (eq_true h)
    simp only [F, hk]
    exact ((hext' _ _ (Nat.find_min' h ht)).2.2 (Nat.find_spec h)).symm
  have hFinj : InjOn F (Ioo a' b') := by
    intro t ht t' ht' h
    obtain ⟨i, hi⟩ := hJcov t ht
    obtain ⟨j, hj⟩ := hJcov t' ht'
    have hi' := hJmono i (max i j) (le_max_left _ _) hi
    have hj' := hJmono j (max i j) (le_max_right _ _) hj
    rw [hF _ t hi', hF _ t' hj'] at h
    exact (seq (max i j)).toOPH.injOn (hsrcK _ ▸ hi') (hsrcK _ ▸ hj') h
  have hFcont : ContinuousOn F (Ioo a' b') := by
    intro t ht
    obtain ⟨k, hk⟩ := hJcov t ht
    have hev : (seq k).toOPH =ᶠ[𝓝 t] F := by
      filter_upwards [isOpen_Ioo.mem_nhds hk] with s hs
      exact (hF k s hs).symm
    exact (((seq k).toOPH.continuousAt (hsrcK k ▸ hk)).congr hev).continuousWithinAt
  have hFopen : ∀ O, IsOpen O → O ⊆ Ioo a' b' → IsOpen (F '' O) := by
    intro O hO hOsub
    have heq : F '' O = ⋃ k, (seq k).toOPH '' (O ∩ Ioo (a k) (b k)) := by
      ext y
      simp only [mem_image, mem_iUnion]
      constructor
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨k, hk⟩ := hJcov t (hOsub ht)
        exact ⟨k, t, ⟨ht, hk⟩, (hF k t hk).symm⟩
      · rintro ⟨k, t, ⟨ht, hk⟩, rfl⟩
        exact ⟨t, ht, hF k t hk⟩
    rw [heq]
    exact isOpen_iUnion fun k => (seq k).toOPH.isOpen_image_of_subset_source
      (hO.inter isOpen_Ioo) (hsrcK k ▸ inter_subset_right)
  set Φ := mkArc F isOpen_Ioo hFinj hFcont hFopen
  have hΦt : Φ.target = univ := by
    rw [mkArc_target]
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨k, hk⟩ := hcover y
    obtain ⟨t, ht, rfl⟩ :=
      ((seq k).toOPH.image_source_eq_target ▸ hk : y ∈ (seq k).toOPH '' (seq k).toOPH.source)
    rw [hsrcK] at ht
    exact ⟨t, hJsub k ht, hF k t ht⟩
  have hab : a' < b' := by
    have := hJsub 0 (show ((a 0 + b 0) / 2) ∈ Ioo (a 0) (b 0) from
      ⟨by linarith [(seq 0).lt], by linarith [(seq 0).lt]⟩)
    exact this.1.trans this.2
  exact ⟨(Homeomorph.Set.univ Y).symm.trans ((Homeomorph.setCongr hΦt).symm.trans
    (Φ.toHomeomorphSourceTarget.symm.trans ((Homeomorph.setCongr (mkArc_source _ _ _ _ _)).trans
      (iooHomeomorphReal hab))))⟩


/-! ### Charts of one-manifolds read on the real line -/

/-- The point of the half-line `EuclideanHalfSpace 1` with coordinate `max t 0`. -/
noncomputable def halfLine (t : ℝ) : EuclideanHalfSpace 1 :=
  ⟨WithLp.toLp 2 fun _ => max t 0, le_max_right t 0⟩

/-- The coordinate of `halfLine t` is `max t 0`. -/
@[simp] theorem halfLine_coord (t : ℝ) : (halfLine t).1 0 = max t 0 := rfl

/-- The map `halfLine` is continuous. -/
theorem continuous_halfLine : Continuous halfLine :=
  ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => by fun_prop)).subtype_mk _

/-- The coordinate of the half-line is continuous. -/
theorem continuous_coord : Continuous fun w : EuclideanHalfSpace 1 => w.1 0 :=
  (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val

/-- Every point of the half-line is `halfLine` of its coordinate. -/
theorem halfLine_coord_self (w : EuclideanHalfSpace 1) : halfLine (w.1 0) = w := by
  apply Subtype.ext
  ext i
  rw [Subsingleton.elim i 0]
  exact max_eq_left w.2

/-- `halfLine` is constant on `(-∞, 0]`. -/
theorem halfLine_of_nonpos {t : ℝ} (ht : t ≤ 0) : halfLine t = halfLine 0 := by
  apply Subtype.ext
  ext i
  simp [halfLine, ht]

/-- The image under `halfLine` of a set stable under `t ↦ max t 0` is the set of points with
coordinate in it. -/
theorem image_halfLine {O : Set ℝ} (hO : ∀ t ∈ O, max t 0 ∈ O) :
    halfLine '' O = (fun w : EuclideanHalfSpace 1 => w.1 0) ⁻¹' O := by
  ext w
  refine ⟨?_, fun hw => ⟨_, hw, halfLine_coord_self w⟩⟩
  rintro ⟨t, ht, rfl⟩
  exact hO t ht

variable {X : Type*} [TopologicalSpace X]

/-- The reading of a chart of a one-manifold with boundary on the real line. -/
noncomputable def chartLine (c : OpenPartialHomeomorph X (EuclideanHalfSpace 1)) (t : ℝ) : X :=
  c.symm (halfLine t)

variable (c : OpenPartialHomeomorph X (EuclideanHalfSpace 1))

/-- The parameters whose point of the half-line lies in the target of a chart form an open
set. -/
theorem isOpen_preimage_target : IsOpen (halfLine ⁻¹' c.target) :=
  c.open_target.preimage continuous_halfLine

/-- The reading of a chart on the line is continuous on the parameters of its target. -/
theorem continuousOn_chartLine : ContinuousOn (chartLine c) (halfLine ⁻¹' c.target) :=
  c.continuousOn_symm.comp continuous_halfLine.continuousOn fun _ ht => ht

/-- The reading of a chart on the line takes values in the source of the chart. -/
theorem chartLine_mem_source {t : ℝ} (ht : halfLine t ∈ c.target) : chartLine c t ∈ c.source :=
  c.map_target ht

/-- The chart after its reading on the line is `halfLine`. -/
theorem apply_chartLine {t : ℝ} (ht : halfLine t ∈ c.target) :
    c (chartLine c t) = halfLine t :=
  c.right_inv ht

/-- The reading of a chart on the line is injective on nonnegative parameters. -/
theorem injOn_chartLine : InjOn (chartLine c) (halfLine ⁻¹' c.target ∩ Ici 0) := by
  intro s hs t ht h
  have := congrArg (fun w : EuclideanHalfSpace 1 => w.1 0)
    ((apply_chartLine c hs.1).symm.trans ((congrArg c h).trans (apply_chartLine c ht.1)))
  simpa [max_eq_left (show (0 : ℝ) ≤ s from hs.2), max_eq_left (show (0 : ℝ) ≤ t from ht.2)]
    using this

/-- The reading of a chart on the line sends open sets of parameters stable under
`t ↦ max t 0` to open sets. -/
theorem isOpen_image_chartLine {O : Set ℝ} (hO : IsOpen O) (hsub : O ⊆ halfLine ⁻¹' c.target)
    (hmax : ∀ t ∈ O, max t 0 ∈ O) : IsOpen (chartLine c '' O) := by
  have : chartLine c '' O = c.symm '' (halfLine '' O) := by
    rw [image_image]; rfl
  rw [this]
  refine c.symm.isOpen_image_of_subset_source ?_ ?_
  · rw [image_halfLine hmax]
    exact hO.preimage continuous_coord
  · rintro _ ⟨t, ht, rfl⟩
    exact hsub ht

/-- The reading of a chart on the line at the coordinate of `c x` is `x`. -/
theorem chartLine_coord {x : X} (hx : x ∈ c.source) : chartLine c ((c x).1 0) = x := by
  rw [chartLine, halfLine_coord_self, c.left_inv hx]

variable {c}

/-- **Arcs at interior points.** Every point outside the boundary of a one-manifold with boundary
lies in the target of an arc whose target avoids the boundary. -/
theorem exists_arc_of_not_mem_manifoldBoundary (h : IsManifoldWithBoundaryOfDim X 0) {x : X}
    (hx : x ∉ manifoldBoundary X 0) :
    ∃ (φ : OpenPartialHomeomorph ℝ X) (k₁ k₂ : ℝ), φ.source = Ioo k₁ k₂ ∧ x ∈ φ.target ∧
      φ.target ⊆ (manifoldBoundary X 0)ᶜ := by
  obtain ⟨c, hxc⟩ := isManifoldWithBoundaryOfDim_iff_forall_exists_chart.1 h x
  have hb : ∀ {y}, y ∈ c.source → (y ∈ manifoldBoundary X 0 ↔ (c y).1 0 = 0) :=
    fun hy => mem_manifoldBoundary_iff_of_chart h c hy
  have hpos : 0 < (c x).1 0 := lt_of_le_of_ne (c x).2 fun h0 => hx ((hb hxc).2 h0.symm)
  have hS : IsOpen (halfLine ⁻¹' c.target ∩ Ioi 0) :=
    (isOpen_preimage_target c).inter isOpen_Ioi
  have hmem : (c x).1 0 ∈ halfLine ⁻¹' c.target ∩ Ioi 0 :=
    ⟨by rw [mem_preimage, halfLine_coord_self]; exact c.map_source hxc, hpos⟩
  obtain ⟨k₁, k₂, hk, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hS.mem_nhds hmem)
  refine ⟨mkArc (chartLine c) isOpen_Ioo
    ((injOn_chartLine c).mono (show Ioo k₁ k₂ ⊆ halfLine ⁻¹' c.target ∩ Ici 0 from
      fun t ht => ⟨(hsub ht).1, (hsub ht).2.le⟩))
    ((continuousOn_chartLine c).mono fun t ht => (hsub ht).1)
    (fun O hO hOs => isOpen_image_chartLine c hO (fun t ht => (hsub (hOs ht)).1)
      fun t ht => by rw [max_eq_left (hsub (hOs ht)).2.le]; exact ht), k₁, k₂, rfl,
    ⟨_, hk, chartLine_coord c hxc⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩ hbd
  have h₁ := (hb (chartLine_mem_source c (hsub ht).1)).1 hbd
  rw [apply_chartLine c (hsub ht).1, halfLine_coord, max_eq_left (hsub ht).2.le] at h₁
  exact (ne_of_gt (hsub ht).2) h₁

/-- **Half-open arcs at boundary points.** A boundary point `p` of a one-manifold with boundary has
a parametrisation `g` of a neighbourhood by `[0, ε)`: `g` is continuous on `(-ε, ε)` and constant
equal to `p` on `(-∞, 0]`, it is injective on `[0, ε)` and sends `(0, ε)` outside the boundary,
it sends open subsets of `(0, ε)` to open sets, and the images of the intervals `(-δ, δ)` are open.
-/
theorem exists_halfArc_of_mem_manifoldBoundary (h : IsManifoldWithBoundaryOfDim X 0) {p : X}
    (hp : p ∈ manifoldBoundary X 0) :
    ∃ (g : ℝ → X) (ε : ℝ), 0 < ε ∧ (∀ t ≤ 0, g t = p) ∧ ContinuousOn g (Ioo (-ε) ε) ∧
      InjOn g (Ico 0 ε) ∧ (∀ t ∈ Ioo 0 ε, g t ∉ manifoldBoundary X 0) ∧
      (∀ O, IsOpen O → O ⊆ Ioo 0 ε → IsOpen (g '' O)) ∧
      ∀ δ, 0 < δ → δ ≤ ε → IsOpen (g '' Ioo (-δ) δ) := by
  obtain ⟨c, hpc⟩ := isManifoldWithBoundaryOfDim_iff_forall_exists_chart.1 h p
  have hb : ∀ {y}, y ∈ c.source → (y ∈ manifoldBoundary X 0 ↔ (c y).1 0 = 0) :=
    fun hy => mem_manifoldBoundary_iff_of_chart h c hy
  have h0 : (c p).1 0 = 0 := (hb hpc).1 hp
  have hmem : (0 : ℝ) ∈ halfLine ⁻¹' c.target := by
    rw [mem_preimage, ← h0, halfLine_coord_self]; exact c.map_source hpc
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.1 ((isOpen_preimage_target c).mem_nhds hmem)
  set ε := min (-l) u with hε
  have hεpos : 0 < ε := lt_min (by linarith) hu
  have hsub' : Ioo (-ε) ε ⊆ halfLine ⁻¹' c.target := fun t ht =>
    hsub ⟨by linarith [ht.1, min_le_left (-l) u], ht.2.trans_le (min_le_right _ _)⟩
  have hp0 : chartLine c 0 = p := by rw [← h0, chartLine_coord c hpc]
  have hconst : ∀ t ≤ 0, chartLine c t = p := fun t ht => by
    rw [chartLine, halfLine_of_nonpos ht, ← chartLine, hp0]
  refine ⟨chartLine c, ε, hεpos, hconst, (continuousOn_chartLine c).mono hsub',
    (injOn_chartLine c).mono (show Ico 0 ε ⊆ halfLine ⁻¹' c.target ∩ Ici 0 from
      fun t ht => ⟨hsub' ⟨by linarith [ht.1], ht.2⟩, ht.1⟩),
    fun t ht hbd => ?_, fun O hO hOs => ?_, fun δ hδ hδε => ?_⟩
  · have ht' := hsub' ⟨by linarith [ht.1], ht.2⟩
    have h₁ := (hb (chartLine_mem_source c ht')).1 hbd
    rw [apply_chartLine c ht', halfLine_coord, max_eq_left ht.1.le] at h₁
    exact (ne_of_gt ht.1) h₁
  · exact isOpen_image_chartLine c hO (fun t ht => hsub' ⟨by linarith [(hOs ht).1], (hOs ht).2⟩)
      fun t ht => by rw [max_eq_left (hOs ht).1.le]; exact ht
  · refine isOpen_image_chartLine c isOpen_Ioo
      (fun t ht => hsub' ⟨by linarith [ht.1], ht.2.trans_le hδε⟩) fun t ht => ⟨?_, ?_⟩
    · linarith [le_max_right t 0]
    · exact max_lt ht.2 hδ

/-- **Arcs into a subset.** An arc whose target lies in a set `W` is an arc of `W`. -/
theorem exists_arc_subtype {W : Set X} [Nonempty W]
    {φ : OpenPartialHomeomorph ℝ X} {k₁ k₂ : ℝ} (hφ : φ.source = Ioo k₁ k₂)
    (hsub : φ.target ⊆ W) :
    ∃ φ' : OpenPartialHomeomorph ℝ W, φ'.source = Ioo k₁ k₂ ∧
      (∀ t ∈ Ioo k₁ k₂, (φ' t : X) = φ t) ∧
      ∀ y (hy : y ∈ φ.target), (⟨y, hsub hy⟩ : W) ∈ φ'.target := by
  classical
  let f : ℝ → W := fun t => if ht : φ t ∈ W then ⟨φ t, ht⟩ else Classical.arbitrary W
  have hW' : ∀ t ∈ Ioo k₁ k₂, φ t ∈ W := fun t ht => hsub (φ.map_source (hφ ▸ ht))
  have hf : ∀ t ∈ Ioo k₁ k₂, (f t : X) = φ t := fun t ht => by
    simp only [f, hW' t ht, ↓reduceDIte]
  have hinj : InjOn f (Ioo k₁ k₂) := fun s hs t ht hst =>
    φ.injOn (hφ ▸ hs) (hφ ▸ ht) ((hf s hs).symm.trans ((congrArg Subtype.val hst).trans (hf t ht)))
  have hc : ContinuousOn f (Ioo k₁ k₂) :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.2
      ((hφ ▸ φ.continuousOn).congr fun t ht => hf t ht)
  have ho : ∀ O, IsOpen O → O ⊆ Ioo k₁ k₂ → IsOpen (f '' O) := by
    intro O hO hOs
    have : f '' O = Subtype.val ⁻¹' (φ '' O) := by
      ext ⟨y, hy⟩
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨t, ht, hft⟩
        exact ⟨t, ht, by rw [← hf t (hOs ht), hft]⟩
      · rintro ⟨t, ht, hφt⟩
        exact ⟨t, ht, Subtype.ext ((hf t (hOs ht)).trans hφt)⟩
    rw [this]
    exact (φ.isOpen_image_of_subset_source hO (hφ ▸ hOs)).preimage continuous_subtype_val
  refine ⟨mkArc f isOpen_Ioo hinj hc ho, rfl, hf, fun y hy => ?_⟩
  obtain ⟨t, ht, rfl⟩ := (φ.image_source_eq_target ▸ hy : y ∈ φ '' φ.source)
  rw [hφ] at ht
  exact ⟨t, ht, Subtype.ext (hf t ht)⟩

/-! ### Ends of the line -/

/-- The point `p` closes the line `H : ℝ → X` at `-∞`: `H t` tends to `p` as `t → -∞`, the sets
`{p} ∪ H((-∞, R))` are neighbourhoods of `p`, and `H t` does not tend to `p` as `t → +∞`. -/
def IsEndAtBot (H : ℝ → X) (p : X) : Prop :=
  Tendsto H atBot (𝓝 p) ∧ (∀ R, insert p (H '' Iio R) ∈ 𝓝 p) ∧ ¬ Tendsto H atTop (𝓝 p)

/-- **Attaching a half-open arc to a line.** Let `H : ℝ → X` be continuous and injective, and let
`g` be constant equal to `p ∉ range H` on `(-∞, 0]`, continuous at `0`, with open images of the
intervals `(-δ, δ)`. If `g = H ∘ u` on `(0, ε)` for a strictly increasing continuous `u`, then `p`
closes the line `H` at `-∞`. -/
theorem isEndAtBot_of_strictMonoOn [T2Space X] {H : ℝ → X} (hH : Continuous H)
    (hHinj : Function.Injective H) {g : ℝ → X} {u : ℝ → ℝ} {ε : ℝ} {p : X} (hε : 0 < ε)
    (hp : p ∉ range H) (hconst : ∀ t ≤ 0, g t = p) (hcont : ContinuousAt g 0)
    (hopen : ∀ δ, 0 < δ → δ ≤ ε → IsOpen (g '' Ioo (-δ) δ))
    (hu : ∀ t ∈ Ioo 0 ε, H (u t) = g t) (hmono : StrictMonoOn u (Ioo 0 ε))
    (hucont : ContinuousOn u (Ioo 0 ε)) : IsEndAtBot H p := by
  have hg0 : g 0 = p := hconst 0 le_rfl
  have hunb : ¬ BddBelow (u '' Ioo 0 ε) := by
    intro hb
    have hlim := hmono.monotoneOn.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.2 hε) hb
    have h₁ : Tendsto (H ∘ u) (𝓝[>] 0) (𝓝 (H (sInf (u '' Ioo 0 ε)))) :=
      (hH.tendsto _).comp hlim
    have h₂ : Tendsto (H ∘ u) (𝓝[>] 0) (𝓝 p) := by
      refine (hg0 ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hε] with t ht
      exact (hu t ht).symm
    exact hp ⟨_, tendsto_nhds_unique h₁ h₂⟩
  rw [not_bddBelow_iff] at hunb
  have hnhd : ∀ δ, 0 < δ → δ ≤ ε → g '' Ioo (-δ) δ ∈ 𝓝 p := fun δ hδ hδε =>
    (hopen δ hδ hδε).mem_nhds ⟨0, ⟨by linarith, hδ⟩, hg0⟩
  refine ⟨?_, fun R => ?_, fun hT => ?_⟩
  · refine (nhds_basis_opens p).tendsto_right_iff.2 fun O ⟨hpO, hO⟩ => ?_
    obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ :=
      mem_nhds_iff_exists_Ioo_subset.1 (hcont.preimage_mem_nhds (hO.mem_nhds (hg0 ▸ hpO)))
    set δ := min r ε
    have hδ : 0 < δ := lt_min hr hε
    have hδε : δ ≤ ε := min_le_right r ε
    have hδr : δ ≤ r := min_le_left r ε
    have hδ₂ : δ / 2 ∈ Ioo 0 ε := ⟨by linarith, by linarith [min_le_right r ε]⟩
    refine eventually_atBot.2 ⟨u (δ / 2) - 1, fun s hs => ?_⟩
    obtain ⟨_, ⟨t₁, ht₁, rfl⟩, hlt⟩ := hunb s
    have ht₁δ : t₁ < δ / 2 := by
      by_contra hle
      rw [not_lt] at hle
      linarith [hmono.monotoneOn hδ₂ ht₁ hle]
    have hpre : IsPreconnected (u '' Ioo 0 (δ / 2 + δ / 4)) :=
      isPreconnected_Ioo.image u (hucont.mono (Ioo_subset_Ioo_right (by linarith)))
    obtain ⟨t, ht, hts⟩ := hpre.Icc_subset
      (mem_image_of_mem u (show t₁ ∈ Ioo 0 (δ / 2 + δ / 4) from ⟨ht₁.1, by linarith⟩))
      (mem_image_of_mem u (show δ / 2 ∈ Ioo 0 (δ / 2 + δ / 4) from ⟨by linarith, by linarith⟩))
      ⟨hlt.le, by linarith⟩
    have htε : t ∈ Ioo 0 ε := ⟨ht.1, by linarith [ht.2, min_le_right r ε]⟩
    rw [← hts, hu t htε]
    exact hsub ⟨by linarith [ht.1], by linarith [ht.2, min_le_left r ε]⟩
  · obtain ⟨_, ⟨t₁, ht₁, rfl⟩, hlt⟩ := hunb R
    refine mem_of_superset (hnhd t₁ ht₁.1 ht₁.2.le) ?_
    rintro _ ⟨t, ht, rfl⟩
    rcases le_or_gt t 0 with h0 | h0
    · exact Or.inl (hconst t h0)
    · refine Or.inr ⟨u t, (hmono ⟨h0, ht.2.trans ht₁.2⟩ ht₁ ht.2).trans hlt, hu t ⟨h0, ?_⟩⟩
      exact ht.2.trans ht₁.2
  · have hε₂ : ε / 2 ∈ Ioo 0 ε := ⟨by linarith, by linarith⟩
    obtain ⟨S, hS⟩ := eventually_atTop.1 (hT (hnhd (ε / 2) (by linarith) (by linarith)))
    obtain ⟨t, ht, hts⟩ := hS (max S (u (ε / 2) + 1)) (le_max_left _ _)
    rcases le_or_gt t 0 with h0 | h0
    · exact hp ⟨_, hts.symm.trans (hconst t h0)⟩
    · have htε : t ∈ Ioo 0 ε := ⟨h0, by linarith [ht.2]⟩
      have := hHinj ((hu t htε).trans hts)
      have hlt := hmono htε hε₂ ht.2
      linarith [le_max_right S (u (ε / 2) + 1)]

/-! ### The interior -/

/-- **The interior is connected.** The complement of the boundary of a preconnected
one-manifold with boundary is preconnected. -/
theorem isPreconnected_compl_manifoldBoundary [PreconnectedSpace X]
    (h : IsManifoldWithBoundaryOfDim X 0) : IsPreconnected (manifoldBoundary X 0)ᶜ := by
  classical
  set B := manifoldBoundary X 0
  choose g ε hε hconst hcont _ hint _ hopenδ using
    fun (p : X) (hp : p ∈ B) => exists_halfArc_of_mem_manifoldBoundary h hp
  set I : ∀ p, p ∈ B → Set X := fun p hp => g p hp '' Ioo 0 (ε p hp)
  have hIsub : ∀ p hp, I p hp ⊆ Bᶜ := by
    rintro p hp _ ⟨t, ht, rfl⟩
    exact hint p hp t ht
  have hIne : ∀ p hp, (I p hp).Nonempty := fun p hp =>
    ((nonempty_Ioo.2 (hε p hp))).image _
  have hIc : ∀ p hp, IsPreconnected (I p hp) := fun p hp =>
    isPreconnected_Ioo.image _ ((hcont p hp).mono (Ioo_subset_Ioo_left (by linarith [hε p hp])))
  have hBo : IsOpen Bᶜ := (isClosed_manifoldBoundary h).isOpen_compl
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hcov hdisj
  have hsplit : ∀ p hp, I p hp ⊆ u ∨ I p hp ⊆ v := fun p hp =>
    isPreconnected_iff_subset_of_disjoint.1 (hIc p hp) u v hu hv ((hIsub p hp).trans hcov)
      (eq_empty_of_subset_empty fun y hy => hdisj ▸ ⟨hIsub p hp hy.1, hy.2⟩)
  let W : Set X → Set X := fun w => (Bᶜ ∩ w) ∪ {p | ∃ hp : p ∈ B, I p hp ⊆ w}
  have hWo : ∀ w, IsOpen w → IsOpen (W w) := by
    intro w hw
    refine isOpen_iff_forall_mem_open.2 fun x hx => ?_
    rcases hx with hx | ⟨hp, hpw⟩
    · exact ⟨Bᶜ ∩ w, subset_union_left, hBo.inter hw, hx⟩
    · refine ⟨g x hp '' Ioo (-ε x hp) (ε x hp), ?_, hopenδ x hp _ (hε x hp) le_rfl,
        ⟨0, ⟨by linarith [hε x hp], hε x hp⟩, hconst x hp 0 le_rfl⟩⟩
      rintro _ ⟨t, ht, rfl⟩
      rcases le_or_gt t 0 with h0 | h0
      · rw [hconst x hp t h0]
        exact Or.inr ⟨hp, hpw⟩
      · have hI : g x hp t ∈ I x hp := ⟨t, ⟨h0, ht.2⟩, rfl⟩
        exact Or.inl ⟨hIsub x hp hI, hpw hI⟩
  have hres := isPreconnected_iff_subset_of_disjoint.1 isPreconnected_univ (W u) (W v)
    (hWo u hu) (hWo v hv) (fun x _ => ?_) ?_
  · rcases hres with hres | hres
    · left
      intro x hx
      rcases hres (mem_univ x) with h' | ⟨hp, -⟩
      · exact h'.2
      · exact absurd hp hx
    · right
      intro x hx
      rcases hres (mem_univ x) with h' | ⟨hp, -⟩
      · exact h'.2
      · exact absurd hp hx
  · by_cases hx : x ∈ B
    · rcases hsplit x hx with h' | h'
      · exact Or.inl (Or.inr ⟨hx, h'⟩)
      · exact Or.inr (Or.inr ⟨hx, h'⟩)
    · rcases hcov hx with h' | h'
      · exact Or.inl (Or.inl ⟨hx, h'⟩)
      · exact Or.inr (Or.inl ⟨hx, h'⟩)
  · refine eq_empty_of_subset_empty fun x hx => ?_
    obtain ⟨-, hxu, hxv⟩ := hx
    rcases hxu with ⟨hx, hxu⟩ | ⟨hp, hpu⟩
    · rcases hxv with ⟨-, hxv⟩ | ⟨hp, -⟩
      · exact hdisj ▸ (⟨hx, hxu, hxv⟩ : x ∈ Bᶜ ∩ (u ∩ v))
      · exact absurd hp hx
    · rcases hxv with ⟨hx, -⟩ | ⟨hp', hpv⟩
      · exact absurd hp hx
      · obtain ⟨y, hy⟩ := hIne x hp
        exact (hdisj.subset (⟨hIsub x hp hy, hpu hy, hpv hy⟩ : y ∈ Bᶜ ∩ (u ∩ v))).elim

/-- A nonempty one-manifold with boundary has a point outside the boundary. -/
theorem nonempty_compl_manifoldBoundary [Nonempty X] (h : IsManifoldWithBoundaryOfDim X 0) :
    (manifoldBoundary X 0)ᶜ.Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty X›
  by_cases hx : x ∈ manifoldBoundary X 0
  · obtain ⟨g, ε, hε, -, -, -, hint, -⟩ := exists_halfArc_of_mem_manifoldBoundary h hx
    exact ⟨g (ε / 2), hint _ ⟨by linarith, by linarith⟩⟩
  · exact ⟨x, hx⟩

/-- **The interior is a line or a circle.** The complement of the boundary of a connected,
Hausdorff, second countable one-manifold with boundary is homeomorphic to `ℝ` or to the circle. -/
theorem nonempty_homeomorph_compl_manifoldBoundary [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] (h : IsManifoldWithBoundaryOfDim X 0) :
    Nonempty (↥(manifoldBoundary X 0)ᶜ ≃ₜ ℝ) ∨ Nonempty (↥(manifoldBoundary X 0)ᶜ ≃ₜ Circle) := by
  have hne := nonempty_compl_manifoldBoundary h
  have : ConnectedSpace ↥(manifoldBoundary X 0)ᶜ :=
    isConnected_iff_connectedSpace.1 ⟨hne, isPreconnected_compl_manifoldBoundary (X := X) h⟩
  have : Nonempty ↥(manifoldBoundary X 0)ᶜ := hne.to_subtype
  refine nonempty_homeomorph_real_or_circle fun y => ?_
  obtain ⟨φ, k₁, k₂, hφ, hy, hsub⟩ := exists_arc_of_not_mem_manifoldBoundary h y.2
  obtain ⟨φ', hφ', -, hmem⟩ := exists_arc_subtype hφ hsub
  exact ⟨φ', k₁, k₂, hφ', hmem _ hy⟩

/-- **The circle case.** If the interior of a preconnected Hausdorff one-manifold with boundary
is a circle,
then the boundary is empty and the manifold is a circle. -/
theorem manifoldBoundary_eq_empty_of_homeomorph_circle [T2Space X] [PreconnectedSpace X]
    (h : IsManifoldWithBoundaryOfDim X 0) (e : ↥(manifoldBoundary X 0)ᶜ ≃ₜ Circle) :
    manifoldBoundary X 0 = ∅ ∧ Nonempty (X ≃ₜ Circle) := by
  have hK : IsCompact (manifoldBoundary X 0)ᶜ :=
    isCompact_iff_compactSpace.2 e.symm.compactSpace
  have hne : (manifoldBoundary X 0)ᶜ.Nonempty := ⟨_, (e.symm 1).2⟩
  have hU : (manifoldBoundary X 0)ᶜ = univ :=
    IsClopen.eq_univ ⟨hK.isClosed, (isClosed_manifoldBoundary h).isOpen_compl⟩ hne
  exact ⟨compl_univ_iff.1 hU,
    ⟨(Homeomorph.Set.univ X).symm.trans ((Homeomorph.setCongr hU.symm).trans e)⟩⟩

/-- **Boundary points are ends of the interior.** If the interior of a Hausdorff one-manifold with
boundary is homeomorphic to `ℝ` through `e`, each boundary point closes the resulting line at
`-∞` or at `+∞`. -/
theorem isEndAtBot_or_of_mem_manifoldBoundary [T2Space X] (h : IsManifoldWithBoundaryOfDim X 0)
    (e : ↥(manifoldBoundary X 0)ᶜ ≃ₜ ℝ) {p : X} (hp : p ∈ manifoldBoundary X 0) :
    IsEndAtBot (fun s => (e.symm s : X)) p ∨ IsEndAtBot (fun s => (e.symm (-s) : X)) p := by
  obtain ⟨g, ε, hε, hconst, hcont, hinj, hint, hopen, hopenδ⟩ :=
    exists_halfArc_of_mem_manifoldBoundary h hp
  have : Nonempty ↥(manifoldBoundary X 0)ᶜ := ⟨e.symm 0⟩
  obtain ⟨β', hβ', hβv, -⟩ := exists_arc_subtype (W := (manifoldBoundary X 0)ᶜ)
    (φ := mkArc g isOpen_Ioo (hinj.mono Ioo_subset_Ico_self)
      (hcont.mono (Ioo_subset_Ioo_left (by linarith))) hopen) rfl
    (by rintro _ ⟨t, ht, rfl⟩; exact hint t ht)
  set u : ℝ → ℝ := fun t => e (β' t)
  have hucont : ContinuousOn u (Ioo 0 ε) :=
    e.continuous.comp_continuousOn (hβ' ▸ β'.continuousOn)
  have huinj : InjOn u (Ioo 0 ε) := e.injective.comp_injOn (hβ' ▸ β'.injOn)
  have hHu : ∀ t ∈ Ioo 0 ε, (e.symm (u t) : X) = g t := fun t ht => by
    simp only [u, Homeomorph.symm_apply_apply]
    exact hβv t ht
  have hcont0 : ContinuousAt g 0 := hcont.continuousAt (Ioo_mem_nhds (by linarith) hε)
  have hHc : Continuous fun s => (e.symm s : X) := continuous_subtype_val.comp e.symm.continuous
  have hHi : Function.Injective fun s => (e.symm s : X) :=
    Subtype.val_injective.comp e.symm.injective
  have hpr : ∀ s, (e.symm s : X) ≠ p := fun s hs => (e.symm s).2 (hs ▸ hp)
  rcases hucont.strictMonoOn_of_injOn_Ioo hε huinj with hm | hm
  · exact Or.inl (isEndAtBot_of_strictMonoOn hHc hHi hε (by rintro ⟨s, hs⟩; exact hpr s hs)
      hconst hcont0 hopenδ hHu hm hucont)
  · refine Or.inr (isEndAtBot_of_strictMonoOn (u := fun t => -u t)
      (hHc.comp continuous_neg) (hHi.comp neg_injective) hε
      (by rintro ⟨s, hs⟩; exact hpr _ hs) hconst hcont0 hopenδ (fun t ht => ?_)
      (fun s hs t ht hst => neg_lt_neg (hm hs ht hst)) hucont.neg)
    change (e.symm (-(-u t)) : X) = g t
    rw [neg_neg]
    exact hHu t ht

/-! ### Attaching end points to a line -/

/-- **Closing a line at one end.** If an open embedding `H : ℝ → X` misses exactly one point `p`,
and `p` closes the line at `-∞`, then `X` is homeomorphic to `[0, ∞)` with `p` at `0`. -/
theorem exists_homeomorph_Ici {H : ℝ → X} {p : X} (hH : IsOpenEmbedding H) (hp : p ∉ range H)
    (hcov : ∀ x, x ∈ range H ∨ x = p) (h₁ : Tendsto H atBot (𝓝 p))
    (h₂ : ∀ R, insert p (H '' Iio R) ∈ 𝓝 p) :
    ∃ E : X ≃ₜ Ici (0 : ℝ), ∀ x, (E x : ℝ) = 0 ↔ x = p := by
  classical
  let Hinv := (hH.toOpenPartialHomeomorph H).symm
  have hHinv : ∀ s, Hinv (H s) = s := fun s =>
    IsOpenEmbedding.toOpenPartialHomeomorph_left_inv H hH
  have hHHinv : ∀ x ∈ range H, H (Hinv x) = x := fun x hx =>
    IsOpenEmbedding.toOpenPartialHomeomorph_right_inv H hH hx
  have hHinvc : ContinuousOn Hinv (range H) := by
    have := (hH.toOpenPartialHomeomorph H).continuousOn_symm
    rwa [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target] at this
  let G₀ : X → ℝ := fun x => if x ∈ range H then Real.exp (Hinv x) else 0
  have hG₀nn : ∀ x, 0 ≤ G₀ x := fun x => by
    by_cases hx : x ∈ range H
    · simp only [G₀, hx, ↓reduceIte]; exact (Real.exp_pos _).le
    · simp only [G₀, hx, ↓reduceIte, le_refl]
  have hG₀H : ∀ s, G₀ (H s) = Real.exp s := fun s => by
    simp only [G₀, mem_range_self, ↓reduceIte, hHinv]
  have hG₀p : G₀ p = 0 := by simp only [G₀, hp, ↓reduceIte]
  let F : Ici (0 : ℝ) → X := fun s => if 0 < (s : ℝ) then H (Real.log s) else p
  have hFpos : ∀ s : Ici (0 : ℝ), 0 < (s : ℝ) → F s = H (Real.log s) := fun s hs => by
    simp only [F, hs, ↓reduceIte]
  have hFzero : ∀ s : Ici (0 : ℝ), ¬ 0 < (s : ℝ) → F s = p := fun s hs => by
    simp only [F, hs, ↓reduceIte]
  have hleft : ∀ x, F ⟨G₀ x, hG₀nn x⟩ = x := by
    intro x
    rcases hcov x with ⟨s, rfl⟩ | rfl
    · rw [hFpos _ (by simp only [hG₀H]; exact Real.exp_pos s)]
      simp only [hG₀H, Real.log_exp]
    · rw [hFzero _ (by simp only [hG₀p, lt_irrefl, not_false_eq_true])]
  have hright : ∀ s : Ici (0 : ℝ), (⟨G₀ (F s), hG₀nn _⟩ : Ici (0 : ℝ)) = s := by
    intro s
    apply Subtype.ext
    by_cases hs : 0 < (s : ℝ)
    · simp only [hFpos s hs, hG₀H, Real.exp_log hs]
    · simp only [hFzero s hs, hG₀p]
      exact (le_antisymm (not_lt.1 hs) s.2).symm
  have hcontF : Continuous F := by
    refine continuous_iff_continuousAt.2 fun s => ?_
    by_cases hs : 0 < (s : ℝ)
    · have hev : (fun s : Ici (0 : ℝ) => H (Real.log s)) =ᶠ[𝓝 s] F := by
        filter_upwards [(isOpen_lt continuous_const continuous_subtype_val).mem_nhds hs]
          with s' hs'
        exact (hFpos s' hs').symm
      exact (hH.continuous.continuousAt.comp ((Real.continuousAt_log hs.ne').comp
        continuous_subtype_val.continuousAt)).congr hev
    · rw [ContinuousAt, hFzero s hs]
      have hs0 : (s : ℝ) = 0 := le_antisymm (not_lt.1 hs) s.2
      refine (nhds_basis_opens p).tendsto_right_iff.2 fun O ⟨hpO, hO⟩ => ?_
      obtain ⟨R, hR⟩ := mem_atBot_sets.1 (h₁ (hO.mem_nhds hpO))
      filter_upwards [(isOpen_lt continuous_subtype_val continuous_const).mem_nhds
        (show (s : ℝ) < Real.exp R by rw [hs0]; exact Real.exp_pos R)] with s' hs'
      by_cases hs'0 : 0 < (s' : ℝ)
      · rw [hFpos s' hs'0]
        exact hR _ ((Real.log_lt_iff_lt_exp hs'0).2 hs').le
      · rw [hFzero s' hs'0]
        exact hpO
  have hcontG₀ : Continuous G₀ := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ range H
    · have hev : (fun x => Real.exp (Hinv x)) =ᶠ[𝓝 x] G₀ := by
        filter_upwards [hH.isOpen_range.mem_nhds hx] with y hy
        simp only [G₀, hy, ↓reduceIte]
      exact (Real.continuous_exp.continuousAt.comp
        (hHinvc.continuousAt (hH.isOpen_range.mem_nhds hx))).congr hev
    · obtain rfl := (hcov x).resolve_left hx
      rw [ContinuousAt, hG₀p]
      refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun y => ha.trans_le (hG₀nn y),
        fun b hb => ?_⟩
      filter_upwards [h₂ (Real.log b)] with y hy
      rcases hy with rfl | ⟨r, hr, rfl⟩
      · rw [hG₀p]; exact hb
      · rw [hG₀H, ← Real.exp_log hb]
        exact Real.exp_lt_exp.2 hr
  refine ⟨⟨⟨fun x => ⟨G₀ x, hG₀nn x⟩, F, hleft, hright⟩, hcontG₀.subtype_mk _, hcontF⟩,
    fun x => ?_⟩
  change G₀ x = 0 ↔ x = p
  rcases hcov x with ⟨s, rfl⟩ | rfl
  · rw [hG₀H]
    exact ⟨fun h0 => absurd h0 (Real.exp_pos s).ne', fun h0 => absurd ⟨s, h0⟩ hp⟩
  · exact ⟨fun _ => rfl, fun _ => hG₀p⟩

/-- **Closing a line at both ends.** If a continuous injection `H : ℝ → X` into a Hausdorff space
misses exactly two points `p ≠ q`, with `H t → p` as `t → -∞` and `H t → q` as `t → +∞`, then `X`
is homeomorphic to `[0, 1]`, with `p` and `q` at the endpoints. -/
theorem exists_homeomorph_Icc [T2Space X] {H : ℝ → X} {p q : X} (hH : Continuous H)
    (hHinj : Function.Injective H) (hp : p ∉ range H) (hq : q ∉ range H) (hpq : p ≠ q)
    (hcov : ∀ x, x ∈ range H ∨ x = p ∨ x = q) (h₁ : Tendsto H atBot (𝓝 p))
    (h₂ : Tendsto H atTop (𝓝 q)) :
    ∃ E : X ≃ₜ Icc (0 : ℝ) 1, ∀ x, ((E x : ℝ) = 0 ∨ (E x : ℝ) = 1) ↔ (x = p ∨ x = q) := by
  classical
  set T : ℝ → ℝ := fun t => Real.tan (Real.pi * t - Real.pi / 2) with hTdef
  have hπ := Real.pi_pos
  have hTmem : ∀ t ∈ Ioo (0 : ℝ) 1,
      Real.pi * t - Real.pi / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hTinj : InjOn T (Ioo 0 1) := fun s hs t ht hst => by
    have := Real.injOn_tan (hTmem s hs) (hTmem t ht) hst
    exact mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  have hTsurj : ∀ r, ∃ t ∈ Ioo (0 : ℝ) 1, T t = r := fun r => by
    refine ⟨(Real.arctan r + Real.pi / 2) / Real.pi,
      ⟨div_pos (by linarith [Real.neg_pi_div_two_lt_arctan r]) hπ,
        (div_lt_one hπ).2 (by linarith [Real.arctan_lt_pi_div_two r])⟩, ?_⟩
    have : Real.pi * ((Real.arctan r + Real.pi / 2) / Real.pi) - Real.pi / 2 = Real.arctan r := by
      field_simp
      ring
    simp only [T, this, Real.tan_arctan]
  have hTcont : ∀ t ∈ Ioo (0 : ℝ) 1, ContinuousAt T t := fun t ht =>
    show ContinuousAt (Real.tan ∘ fun t : ℝ => Real.pi * t - Real.pi / 2) t from
      ContinuousAt.comp (f := fun t : ℝ => Real.pi * t - Real.pi / 2)
        (Real.continuousOn_tan_Ioo.continuousAt (Ioo_mem_nhds (hTmem t ht).1 (hTmem t ht).2))
        (by fun_prop)
  have hTbot : Tendsto T (𝓝[>] 0) atBot := by
    refine Real.tendsto_tan_neg_pi_div_two.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact ((by fun_prop : Continuous fun t : ℝ => Real.pi * t - Real.pi / 2).tendsto' 0 _
        (by ring)).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun t (ht : 0 < t) =>
        show -(Real.pi / 2) < Real.pi * t - Real.pi / 2 by nlinarith
  have hTtop : Tendsto T (𝓝[<] 1) atTop := by
    refine Real.tendsto_tan_pi_div_two.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact ((by fun_prop : Continuous fun t : ℝ => Real.pi * t - Real.pi / 2).tendsto' 1 _
        (by ring)).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun t (ht : t < 1) =>
        show Real.pi * t - Real.pi / 2 < Real.pi / 2 by nlinarith
  let F : Icc (0 : ℝ) 1 → X := fun s =>
    if (s : ℝ) ≤ 0 then p else if 1 ≤ (s : ℝ) then q else H (T s)
  have hF0 : ∀ s : Icc (0 : ℝ) 1, (s : ℝ) = 0 → F s = p := fun s hs => by
    simp only [F, hs, le_refl, ↓reduceIte]
  have hF1 : ∀ s : Icc (0 : ℝ) 1, (s : ℝ) = 1 → F s = q := fun s hs => by
    simp only [F, hs, le_refl, ↓reduceIte]; norm_num
  have hFm : ∀ s : Icc (0 : ℝ) 1, 0 < (s : ℝ) → (s : ℝ) < 1 → F s = H (T s) := fun s h0 h1 => by
    simp only [F, not_le.2 h0, not_le.2 h1, ↓reduceIte]
  have hcases : ∀ s : Icc (0 : ℝ) 1, (s : ℝ) = 0 ∨ (s : ℝ) = 1 ∨ (0 < (s : ℝ) ∧ (s : ℝ) < 1) :=
    fun s => by
      rcases s.2.1.eq_or_lt with h | h
      · exact Or.inl h.symm
      rcases s.2.2.eq_or_lt with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr ⟨h, h'⟩)
  have hFinj : Function.Injective F := by
    intro s s' hss'
    rcases hcases s with hs | hs | hs <;> rcases hcases s' with hs' | hs' | hs'
    · exact Subtype.ext (hs.trans hs'.symm)
    · exact absurd ((hF0 s hs).symm.trans (hss'.trans (hF1 s' hs'))) hpq
    · exact absurd ⟨_, ((hss'.trans (hFm s' hs'.1 hs'.2)).symm.trans (hF0 s hs))⟩ hp
    · exact absurd ((hF0 s' hs').symm.trans (hss'.symm.trans (hF1 s hs))) hpq
    · exact Subtype.ext (hs.trans hs'.symm)
    · exact absurd ⟨_, ((hss'.trans (hFm s' hs'.1 hs'.2)).symm.trans (hF1 s hs))⟩ hq
    · exact absurd ⟨_, ((hss'.symm.trans (hFm s hs.1 hs.2)).symm.trans (hF0 s' hs'))⟩ hp
    · exact absurd ⟨_, ((hss'.symm.trans (hFm s hs.1 hs.2)).symm.trans (hF1 s' hs'))⟩ hq
    · rw [hFm s hs.1 hs.2, hFm s' hs'.1 hs'.2] at hss'
      exact Subtype.ext (hTinj hs hs' (hHinj hss'))
  have hFsurj : Function.Surjective F := by
    intro x
    rcases hcov x with ⟨r, rfl⟩ | rfl | rfl
    · obtain ⟨t, ht, rfl⟩ := hTsurj r
      exact ⟨⟨t, Ioo_subset_Icc_self ht⟩, hFm _ ht.1 ht.2⟩
    · exact ⟨⟨0, le_rfl, zero_le_one⟩, hF0 _ rfl⟩
    · exact ⟨⟨1, zero_le_one, le_rfl⟩, hF1 _ rfl⟩
  have hcontF : Continuous F := by
    refine continuous_iff_continuousAt.2 fun s => ?_
    rcases hcases s with hs | hs | hs
    · rw [ContinuousAt, hF0 s hs]
      refine (nhds_basis_opens p).tendsto_right_iff.2 fun O ⟨hpO, hO⟩ => ?_
      obtain ⟨R, hR⟩ := mem_atBot_sets.1 (h₁ (hO.mem_nhds hpO))
      obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
        (hTbot.eventually (eventually_le_atBot R))
      filter_upwards [(isOpen_lt continuous_subtype_val continuous_const).mem_nhds
        (show (s : ℝ) < min u 1 by rw [hs]; exact lt_min hu zero_lt_one)] with s' hs'
      rcases hcases s' with h' | h' | h'
      · rw [hF0 s' h']; exact hpO
      · exact absurd (hs'.trans_le (min_le_right u 1)) (by rw [h']; exact lt_irrefl 1)
      · rw [hFm s' h'.1 h'.2]
        exact hR _ (hsub ⟨h'.1, hs'.trans_le (min_le_left u 1)⟩)
    · rw [ContinuousAt, hF1 s hs]
      refine (nhds_basis_opens q).tendsto_right_iff.2 fun O ⟨hqO, hO⟩ => ?_
      obtain ⟨R, hR⟩ := mem_atTop_sets.1 (h₂ (hO.mem_nhds hqO))
      obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
        (hTtop.eventually (eventually_ge_atTop R))
      filter_upwards [(isOpen_lt continuous_const continuous_subtype_val).mem_nhds
        (show max l 0 < (s : ℝ) by rw [hs]; exact max_lt hl zero_lt_one)] with s' hs'
      rcases hcases s' with h' | h' | h'
      · exact absurd ((le_max_right l 0).trans_lt hs') (by rw [h']; exact lt_irrefl 0)
      · rw [hF1 s' h']; exact hqO
      · rw [hFm s' h'.1 h'.2]
        exact hR _ (hsub ⟨(le_max_left l 0).trans_lt hs', h'.2⟩)
    · have hev : (fun s : Icc (0 : ℝ) 1 => H (T s)) =ᶠ[𝓝 s] F := by
        filter_upwards [((isOpen_lt continuous_const continuous_subtype_val).inter
          (isOpen_lt continuous_subtype_val continuous_const)).mem_nhds hs] with s' hs'
        exact (hFm s' hs'.1 hs'.2).symm
      exact (hH.continuousAt.comp ((hTcont s hs).comp
        continuous_subtype_val.continuousAt)).congr hev
  let E₀ : Icc (0 : ℝ) 1 ≃ₜ X :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hFinj, hFsurj⟩) hcontF
  refine ⟨E₀.symm, fun x => ?_⟩
  obtain ⟨s, rfl⟩ := hFsurj x
  have hE : E₀.symm (F s) = s := E₀.symm_apply_apply s
  rw [hE]
  rcases hcases s with hs | hs | hs
  · simp only [hs, true_or, hF0 s hs]
  · simp only [hs, one_ne_zero, or_true, hF1 s hs]
  · rw [hFm s hs.1 hs.2]
    refine ⟨fun h' => absurd h' (by rintro (h' | h') <;> linarith [hs.1, hs.2]), fun h' => ?_⟩
    rcases h' with h' | h'
    · exact absurd ⟨_, h'⟩ hp
    · exact absurd ⟨_, h'⟩ hq

end OneManifold

open OneManifold

/-- **Classification of one-dimensional manifolds with boundary.** A connected, Hausdorff, second
countable one-manifold with boundary is homeomorphic to `[0, 1]` with boundary the two endpoints,
to the circle with empty boundary, to `[0, ∞)` with boundary the endpoint, or to `ℝ` with empty
boundary. -/
theorem classification_oneManifold {X : Type*} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ConnectedSpace X] (h : IsManifoldWithBoundaryOfDim X 0) :
    (∃ e : X ≃ₜ Icc (0 : ℝ) 1,
        ∀ x, x ∈ manifoldBoundary X 0 ↔ ((e x : ℝ) = 0 ∨ (e x : ℝ) = 1)) ∨
      (Nonempty (X ≃ₜ Circle) ∧ manifoldBoundary X 0 = ∅) ∨
      (∃ e : X ≃ₜ Ici (0 : ℝ), ∀ x, x ∈ manifoldBoundary X 0 ↔ (e x : ℝ) = 0) ∨
      (Nonempty (X ≃ₜ ℝ) ∧ manifoldBoundary X 0 = ∅) := by
  classical
  set B := manifoldBoundary X 0 with hBdef
  rcases nonempty_homeomorph_compl_manifoldBoundary h with he | he
  swap
  · obtain ⟨e⟩ := he
    obtain ⟨hB, hc⟩ := manifoldBoundary_eq_empty_of_homeomorph_circle h e
    exact Or.inr (Or.inl ⟨hc, hB⟩)
  obtain ⟨e⟩ := he
  set H : ℝ → X := fun s => (e.symm s : X) with hHdef
  set H' : ℝ → X := fun s => (e.symm (-s) : X) with hH'def
  have hHe : IsOpenEmbedding H :=
    (isClosed_manifoldBoundary h).isOpen_compl.isOpenEmbedding_subtypeVal.comp
      e.symm.isOpenEmbedding
  have hH'e : IsOpenEmbedding H' := hHe.comp (Homeomorph.neg ℝ).isOpenEmbedding
  have hrange : ∀ x, x ∈ range H ↔ x ∉ B := fun x =>
    ⟨by rintro ⟨s, rfl⟩; exact (e.symm s).2, fun hx => ⟨e ⟨x, hx⟩, by simp [H]⟩⟩
  have hrange' : ∀ x, x ∈ range H' ↔ x ∉ B := fun x =>
    ⟨by rintro ⟨s, rfl⟩; exact (e.symm (-s)).2, fun hx => ⟨-e ⟨x, hx⟩, by simp [H']⟩⟩
  have hHH' : H = H' ∘ Neg.neg := funext fun s => by simp [H, H']
  have hTop : ∀ q, IsEndAtBot H' q → Tendsto H atTop (𝓝 q) := fun q hq => by
    rw [hHH']
    exact hq.1.comp tendsto_neg_atTop_atBot
  have hatt : ∀ p ∈ B, IsEndAtBot H p ∨ IsEndAtBot H' p := fun p hp =>
    isEndAtBot_or_of_mem_manifoldBoundary h e hp
  have huniq : ∀ {G : ℝ → X} {p q}, IsEndAtBot G p → IsEndAtBot G q → p = q :=
    fun hp hq => tendsto_nhds_unique hp.1 hq.1
  by_cases hbot : ∃ p ∈ B, IsEndAtBot H p <;> by_cases htop : ∃ q ∈ B, IsEndAtBot H' q
  · obtain ⟨p, hpB, hp⟩ := hbot
    obtain ⟨q, hqB, hq⟩ := htop
    have hpq : p ≠ q := by
      rintro rfl
      exact hp.2.2 (hTop p hq)
    have hBeq : ∀ x, x ∈ B ↔ x = p ∨ x = q := fun x =>
      ⟨fun hx => (hatt x hx).imp (huniq · hp) (huniq · hq), by rintro (rfl | rfl) <;> assumption⟩
    obtain ⟨E, hE⟩ := exists_homeomorph_Icc hHe.continuous hHe.injective
      (fun h' => (hrange p).1 h' hpB) (fun h' => (hrange q).1 h' hqB) hpq
      (fun x => by
        by_cases hx : x ∈ B
        · exact Or.inr ((hBeq x).1 hx)
        · exact Or.inl ((hrange x).2 hx)) hp.1 (hTop q hq)
    exact Or.inl ⟨E, fun x => (hBeq x).trans (hE x).symm⟩
  · obtain ⟨p, hpB, hp⟩ := hbot
    have hBeq : ∀ x, x ∈ B ↔ x = p := fun x =>
      ⟨fun hx => huniq ((hatt x hx).resolve_right fun h' => htop ⟨x, hx, h'⟩) hp,
        by rintro rfl; exact hpB⟩
    obtain ⟨E, hE⟩ := exists_homeomorph_Ici hHe (fun h' => (hrange p).1 h' hpB)
      (fun x => by
        by_cases hx : x ∈ B
        · exact Or.inr ((hBeq x).1 hx)
        · exact Or.inl ((hrange x).2 hx)) hp.1 hp.2.1
    exact Or.inr (Or.inr (Or.inl ⟨E, fun x => (hBeq x).trans (hE x).symm⟩))
  · obtain ⟨q, hqB, hq⟩ := htop
    have hBeq : ∀ x, x ∈ B ↔ x = q := fun x =>
      ⟨fun hx => huniq ((hatt x hx).resolve_left fun h' => hbot ⟨x, hx, h'⟩) hq,
        by rintro rfl; exact hqB⟩
    obtain ⟨E, hE⟩ := exists_homeomorph_Ici hH'e (fun h' => (hrange' q).1 h' hqB)
      (fun x => by
        by_cases hx : x ∈ B
        · exact Or.inr ((hBeq x).1 hx)
        · exact Or.inl ((hrange' x).2 hx)) hq.1 hq.2.1
    exact Or.inr (Or.inr (Or.inl ⟨E, fun x => (hBeq x).trans (hE x).symm⟩))
  · have hB : B = ∅ := eq_empty_of_forall_notMem fun x hx =>
      (hatt x hx).elim (fun h' => hbot ⟨x, hx, h'⟩) fun h' => htop ⟨x, hx, h'⟩
    have hU : (univ : Set X) = Bᶜ := by rw [hB, compl_empty]
    exact Or.inr (Or.inr (Or.inr
      ⟨⟨(Homeomorph.Set.univ X).symm.trans ((Homeomorph.setCongr hU).trans e)⟩, hB⟩))

/-- **Classification of compact one-manifolds with boundary.** A compact, connected, Hausdorff,
second countable one-manifold with boundary is homeomorphic to `[0, 1]` with boundary the two
endpoints, or to the circle with empty boundary. -/
theorem classification_oneManifold_of_compactSpace {X : Type*} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ConnectedSpace X] [CompactSpace X]
    (h : IsManifoldWithBoundaryOfDim X 0) :
    (∃ e : X ≃ₜ Icc (0 : ℝ) 1,
        ∀ x, x ∈ manifoldBoundary X 0 ↔ ((e x : ℝ) = 0 ∨ (e x : ℝ) = 1)) ∨
      (Nonempty (X ≃ₜ Circle) ∧ manifoldBoundary X 0 = ∅) := by
  rcases classification_oneManifold h with h' | h' | ⟨e, -⟩ | ⟨he, -⟩
  · exact Or.inl h'
  · exact Or.inr h'
  · have : CompactSpace (Ici (0 : ℝ)) := e.compactSpace
    exact absurd (isCompact_iff_compactSpace.2 this).bddAbove (not_bddAbove_Ici 0)
  · obtain ⟨e⟩ := he
    have : CompactSpace ℝ := e.compactSpace
    exact absurd (isCompact_univ (X := ℝ)).bddAbove not_bddAbove_univ

/-- **Classification of noncompact one-manifolds with boundary.** A noncompact, connected,
Hausdorff, second countable one-manifold with boundary is homeomorphic to `[0, ∞)` with boundary
the endpoint, or to `ℝ` with empty boundary. -/
theorem classification_oneManifold_of_noncompactSpace {X : Type*} [TopologicalSpace X]
    [T2Space X] [SecondCountableTopology X] [ConnectedSpace X] [NoncompactSpace X]
    (h : IsManifoldWithBoundaryOfDim X 0) :
    (∃ e : X ≃ₜ Ici (0 : ℝ), ∀ x, x ∈ manifoldBoundary X 0 ↔ (e x : ℝ) = 0) ∨
      (Nonempty (X ≃ₜ ℝ) ∧ manifoldBoundary X 0 = ∅) := by
  rcases classification_oneManifold h with ⟨e, -⟩ | ⟨he, -⟩ | h' | h'
  · have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
    exact absurd e.symm.compactSpace (not_compactSpace_iff.2 ‹_›)
  · obtain ⟨e⟩ := he
    exact absurd e.symm.compactSpace (not_compactSpace_iff.2 ‹_›)
  · exact Or.inl h'
  · exact Or.inr h'

end TopComb
