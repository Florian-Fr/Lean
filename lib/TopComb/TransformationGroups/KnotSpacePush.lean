module

public import TopComb.TransformationGroups.KnotSpaceClass
public import TauCeti.Geometry.Manifold.Connected
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Isotopies moving finite sets, and their extension over a collar

Let `B` be a compact connected manifold of dimension at least two. The homeomorphisms of `B` at the
end of an isotopy of the identity form a group (`TopComb.isotopicToId`). This group induces every
permutation of every finite subset of `B` (`TopComb.exists_isotopicToId_perm`): points can be pushed
in charts, the complement of a finite set is connected, and a further point is used to exchange two
points. If `B` has a collar in `X`, then these homeomorphisms extend over `X`
(`TopComb.BoundaryCollar.exists_extend`).

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
  Section V.10, p. 286.
-/

@[expose] public section

noncomputable section

open Set Function Topology unitInterval Metric TauCeti

namespace TopComb

/-! ### The group of homeomorphisms isotopic to the identity -/

section Group

variable {B : Type*} [TopologicalSpace B]

/-- **The homeomorphisms isotopic to the identity relative to `K`**: the homeomorphisms `φ` of `B`
for which there is a homeomorphism `F` of `B × [0, 1]` over `[0, 1]` with `F(b, 0) = (b, 0)`,
`F(b, 1) = (φ(b), 1)`, and `F(b, t) = (b, t)` for `b ∈ K`. -/
def isotopicToId (K : Set B) : Subgroup (B ≃ₜ B) where
  carrier := {φ | ∃ F : B × I ≃ₜ B × I, (∀ p, (F p).2 = p.2) ∧ (∀ b, F (b, 0) = (b, 0)) ∧
    (∀ b, F (b, 1) = (φ b, 1)) ∧ ∀ b ∈ K, ∀ t, F (b, t) = (b, t)}
  one_mem' := ⟨Homeomorph.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  mul_mem' := by
    rintro φ ψ ⟨F, hF, hF₀, hF₁, hK⟩ ⟨F', hF', hF₀', hF₁', hK'⟩
    refine ⟨F'.trans F, fun p => (hF _).trans (hF' p), fun b => ?_, fun b => ?_, fun b hb t => ?_⟩
    · rw [Homeomorph.trans_apply, hF₀', hF₀]
    · rw [Homeomorph.trans_apply, hF₁', hF₁]
      rfl
    · rw [Homeomorph.trans_apply, hK' b hb, hK b hb]
  inv_mem' := by
    rintro φ ⟨F, hF, hF₀, hF₁, hK⟩
    refine ⟨F.symm, fun p => ?_, fun b => ?_, fun b => ?_, fun b hb t => ?_⟩
    · rw [← hF, F.apply_symm_apply]
    · rw [F.symm_apply_eq, hF₀]
    · rw [F.symm_apply_eq, hF₁]
      exact Prod.ext (φ.apply_symm_apply b).symm rfl
    · rw [F.symm_apply_eq, hK b hb]

theorem isotopicToId_mono {K K' : Set B} (h : K ⊆ K') : isotopicToId K' ≤ isotopicToId K :=
  fun _ ⟨F, hF, hF₀, hF₁, hK⟩ => ⟨F, hF, hF₀, hF₁, fun b hb => hK b (h hb)⟩

/-- The points of `K` are fixed. -/
theorem apply_eq_of_mem_isotopicToId {K : Set B} {φ : B ≃ₜ B} (hφ : φ ∈ isotopicToId K) {b : B}
    (hb : b ∈ K) : φ b = b := by
  obtain ⟨F, -, -, hF₁, hK⟩ := hφ
  exact (Prod.ext_iff.1 ((hF₁ b).symm.trans (hK b hb 1))).1

/-- The end of an isotopy of the identity. -/
theorem exists_isotopicToId_of_homeomorph {K : Set B} (F : B × I ≃ₜ B × I)
    (hF : ∀ p, (F p).2 = p.2) (hF₀ : ∀ b, F (b, 0) = (b, 0))
    (hK : ∀ b ∈ K, ∀ t, F (b, t) = (b, t)) :
    ∃ φ ∈ isotopicToId K, ∀ b, F (b, 1) = (φ b, 1) := by
  have hs (p) : (F.symm p).2 = p.2 := by rw [← hF, F.apply_symm_apply]
  have h₁ (b) : F (b, 1) = ((F (b, 1)).1, 1) := Prod.ext rfl (hF _)
  have h₂ (b) : F.symm (b, 1) = ((F.symm (b, 1)).1, 1) := Prod.ext rfl (hs _)
  let φ : B ≃ₜ B :=
    { toFun := fun b => (F (b, 1)).1
      invFun := fun b => (F.symm (b, 1)).1
      left_inv := fun b => by
        change (F.symm ((F (b, 1)).1, 1)).1 = b
        rw [← h₁, F.symm_apply_apply]
      right_inv := fun b => by
        change (F ((F.symm (b, 1)).1, 1)).1 = b
        rw [← h₂, F.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨φ, ⟨F, hF, hF₀, h₁, hK⟩, h₁⟩

/-- **Restriction to a set with complement in `K`**: a homeomorphism isotopic to the identity
relative to `K` restricts to every set `D ⊇ B - K`, with the same property. -/
theorem exists_isotopicToId_restrict {K D : Set B} (hD : Kᶜ ⊆ D) {φ : B ≃ₜ B}
    (hφ : φ ∈ isotopicToId K) :
    ∃ ψ ∈ isotopicToId (∅ : Set D), ∀ d : D, (ψ d : B) = φ d := by
  obtain ⟨F, hF, hF₀, hF₁, hK⟩ := hφ
  have key (G : B × I ≃ₜ B × I) (hG : ∀ p, (G p).2 = p.2) (hG' : ∀ b ∈ K, ∀ t, G (b, t) = (b, t))
      (b : B) (hb : b ∈ D) (t : I) : (G (b, t)).1 ∈ D := by
    by_cases h : (G (b, t)).1 ∈ K
    · have h₁ : G ((G (b, t)).1, t) = G (b, t) :=
        (hG' _ h t).trans (Prod.ext rfl (hG (b, t)).symm)
      rw [(Prod.ext_iff.1 (G.injective h₁)).1]
      exact hb
    · exact hD h
  have hs (p) : (F.symm p).2 = p.2 := by rw [← hF, F.apply_symm_apply]
  have hKs (b) (hb : b ∈ K) (t) : F.symm (b, t) = (b, t) := by rw [F.symm_apply_eq, hK b hb]
  let F' : D × I ≃ₜ D × I :=
    { toFun := fun p => (⟨(F (p.1, p.2)).1, key F hF hK _ p.1.2 _⟩, p.2)
      invFun := fun p => (⟨(F.symm (p.1, p.2)).1, key F.symm hs hKs _ p.1.2 _⟩, p.2)
      left_inv := fun p => Prod.ext (Subtype.ext (by
        change (F.symm ((F (p.1, p.2)).1, p.2)).1 = p.1
        rw [show ((F (p.1, p.2)).1, p.2) = F (p.1, p.2) from
            Prod.ext rfl (hF (p.1, p.2)).symm,
          F.symm_apply_apply])) rfl
      right_inv := fun p => Prod.ext (Subtype.ext (by
        change (F ((F.symm (p.1, p.2)).1, p.2)).1 = p.1
        rw [show ((F.symm (p.1, p.2)).1, p.2) = F.symm (p.1, p.2) from
            Prod.ext rfl (hs (p.1, p.2)).symm,
          F.apply_symm_apply])) rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨ψ, hψ, h⟩ := exists_isotopicToId_of_homeomorph (K := (∅ : Set D)) F' (fun _ => rfl)
    (fun d => Prod.ext (Subtype.ext (Prod.ext_iff.1 (hF₀ d)).1) rfl) fun _ hb => hb.elim
  refine ⟨ψ, hψ, fun d => ?_⟩
  have h₁ : (F (d, 1)).1 = ψ d := congrArg Subtype.val (Prod.ext_iff.1 (h d)).1
  rw [← h₁, hF₁]

/-- **Transport** of an isotopy of the identity along a homeomorphism `h : D ≅ D'`. -/
theorem conj_mem_isotopicToId {D : Type*} [TopologicalSpace D] (h : B ≃ₜ D) {ψ : B ≃ₜ B}
    (hψ : ψ ∈ isotopicToId (∅ : Set B)) : (h.symm.trans ψ).trans h ∈ isotopicToId (∅ : Set D) := by
  obtain ⟨F, hF, hF₀, hF₁, -⟩ := hψ
  let e := h.prodCongr (Homeomorph.refl I)
  have he (d : D) (t : I) : e (e.symm (d, t)) = (d, t) := e.apply_symm_apply _
  refine ⟨(e.symm.trans F).trans e, fun p => hF _, fun d => ?_, fun d => ?_, fun _ h => h.elim⟩
  · change e (F (h.symm d, 0)) = _
    rw [hF₀]
    exact he d 0
  · change e (F (h.symm d, 1)) = _
    rw [hF₁]
    rfl

end Group

/-! ### Pushes in a normed space -/

section Push

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The push `v ↦ v + t max(0, 1 - |v - c|/ρ) p`. -/
def push (c p : E) (ρ : ℝ) (t : I) (v : E) : E := v + (t * max 0 (1 - ‖v - c‖ / ρ)) • p

theorem continuous_push (c p : E) (ρ : ℝ) : Continuous fun q : E × I => push c p ρ q.2 q.1 := by
  unfold push
  fun_prop

theorem push_zero (c p : E) (ρ : ℝ) (v : E) : push c p ρ 0 v = v := by simp [push]

theorem push_center (c p : E) (ρ : ℝ) : push c p ρ 1 c = c + p := by simp [push]

theorem push_of_le {c p : E} {ρ : ℝ} (hρ : 0 < ρ) (t : I) {v : E} (hv : ρ ≤ ‖v - c‖) :
    push c p ρ t v = v := by
  have : 1 - ‖v - c‖ / ρ ≤ 0 := sub_nonpos.2 ((one_le_div hρ).2 hv)
  simp [push, max_eq_left this]

/-- The push is the identity perturbed by a contraction. -/
theorem norm_push_sub {c p : E} {ρ : ℝ} (hρ : 0 < ρ) (t : I) (v w : E) :
    ‖(t * max 0 (1 - ‖v - c‖ / ρ)) • p - (t * max 0 (1 - ‖w - c‖ / ρ)) • p‖ ≤
      ‖p‖ / ρ * ‖v - w‖ := by
  rw [← sub_smul, norm_smul, ← mul_sub, norm_mul]
  have h₁ : ‖(t : ℝ)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg t.2.1]
    exact t.2.2
  have h₂ : ‖max 0 (1 - ‖v - c‖ / ρ) - max 0 (1 - ‖w - c‖ / ρ)‖ ≤ ‖v - w‖ / ρ := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), sub_sub_sub_cancel_left, ← sub_div,
      abs_div, abs_of_pos hρ]
    refine div_le_div_of_nonneg_right ?_ hρ.le
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_cancel_right, norm_sub_rev]
  calc _ ≤ 1 * (‖v - w‖ / ρ) * ‖p‖ := by gcongr
    _ = _ := by ring

theorem bijective_push [CompleteSpace E] {c p : E} {ρ : ℝ} (hp : ‖p‖ < ρ) (t : I) :
    Bijective (push c p ρ t) := by
  have hρ : 0 < ρ := (norm_nonneg p).trans_lt hp
  have hlt : ‖p‖ / ρ < 1 := (div_lt_one hρ).2 hp
  constructor
  · intro v w h
    have h₁ : v - w =
        (t * max 0 (1 - ‖w - c‖ / ρ)) • p - (t * max 0 (1 - ‖v - c‖ / ρ)) • p :=
      sub_eq_sub_iff_add_eq_add.2 (by rw [show v + _ = w + _ from h, add_comm])
    have h₂ := norm_push_sub (c := c) (p := p) hρ t w v
    rw [← h₁, norm_sub_rev w v] at h₂
    by_contra hne
    have : 0 < ‖v - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    nlinarith
  · intro y
    have hc : ContractingWith ⟨‖p‖ / ρ, by positivity⟩
        fun v => y - (t * max 0 (1 - ‖v - c‖ / ρ)) • p := by
      refine ⟨hlt, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev v w]
      exact norm_push_sub hρ t w v
    exact ⟨hc.fixedPoint _, by
      have := hc.fixedPoint_isFixedPt
      exact eq_sub_iff_add_eq.1 this.symm⟩

end Push

/-! ### Pushes in a compact manifold -/

section Manifold

variable {B : Type*} [TopologicalSpace B] [T2Space B] [CompactSpace B]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E B]

variable (E) in
include E in
/-- **Local pushes**: a point `x` of a compact manifold is moved to every near point by a
homeomorphism isotopic to the identity relative to the complement of a given neighbourhood of
`x`. -/
theorem eventually_exists_isotopicToId {x : B} {N : Set B} (hN : N ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, ∃ φ ∈ isotopicToId Nᶜ, φ x = y := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source E x
  obtain ⟨ρ, hρ, hρN⟩ : ∃ ρ > 0, closedBall (e x) ρ ⊆ e.target ∩ e.symm ⁻¹' N := by
    refine nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem (e.open_target.mem_nhds
      (e.map_source hx)) ?_)
    exact (e.continuousAt_symm (e.map_source hx)).preimage_mem_nhds (by rwa [e.left_inv hx])
  filter_upwards [e.open_source.mem_nhds hx, (e.continuousAt hx).preimage_mem_nhds
    (ball_mem_nhds _ hρ)] with y hy hyρ
  let c := e x
  let p := e y - c
  have hp : ‖p‖ < ρ := mem_ball_iff_norm.1 hyρ
  have hbij := bijective_push (c := c) hp
  have hfix (t : I) {v : E} (hv : v ∉ closedBall c ρ) : push c p ρ t v = v :=
    push_of_le hρ t (by rw [mem_closedBall_iff_norm, not_le] at hv; exact hv.le)
  have hmaps (t : I) {v : E} (hv : v ∈ e.target) : push c p ρ t v ∈ e.target := by
    by_cases h : push c p ρ t v ∈ closedBall c ρ
    · exact (hρN h).1
    · rwa [(hbij t).1 (hfix t h)]
  let G : B × I → B × I := fun q =>
    (if q.1 ∈ e.source then e.symm (push c p ρ q.2 (e q.1)) else q.1, q.2)
  have hG₁ {b : B} (hb : b ∈ e.source) (t : I) : G (b, t) = (e.symm (push c p ρ t (e b)), t) :=
    Prod.ext (ite_eq_left hb) rfl
  have hG₂ {b : B} (hb : b ∉ e.symm '' closedBall c ρ) (t : I) : G (b, t) = (b, t) := by
    by_cases h : b ∈ e.source
    · rw [hG₁ h, hfix t fun h' => hb ⟨_, h', e.left_inv h⟩, e.left_inv h]
    · exact Prod.ext (ite_eq_right h) rfl
  have hK : IsClosed (e.symm '' closedBall c ρ) :=
    ((isCompact_closedBall c ρ).image_of_continuousOn
      (e.continuousOn_symm.mono fun v hv => (hρN hv).1)).isClosed
  have hGc : Continuous G := by
    refine continuous_iff_continuousAt.2 fun ⟨b, t⟩ => ?_
    by_cases hb : b ∈ e.source
    · have h₁ : ContinuousOn (fun q : B × I => (e.symm (push c p ρ q.2 (e q.1)), q.2))
          (e.source ×ˢ univ) := by
        refine ContinuousOn.prodMk ?_ continuousOn_snd
        refine e.continuousOn_symm.comp ((continuous_push c p ρ).comp_continuousOn
          (ContinuousOn.prodMk (e.continuousOn.comp continuousOn_fst
            fun (q : B × I) (hq : q ∈ e.source ×ˢ univ) => hq.1) continuousOn_snd)) ?_
        exact fun q hq => hmaps _ (e.map_source hq.1)
      have h₂ : e.source ×ˢ univ ∈ 𝓝 (b, t) :=
        (e.open_source.prod isOpen_univ).mem_nhds ⟨hb, mem_univ _⟩
      exact (h₁.congr fun q hq => hG₁ hq.1 q.2).continuousAt h₂
    · have hb' : b ∉ e.symm '' closedBall c ρ := fun ⟨v, hv, hvb⟩ =>
        hb (hvb ▸ e.map_target (hρN hv).1)
      refine continuousAt_id.congr ?_
      filter_upwards [(hK.isOpen_compl.prod isOpen_univ).mem_nhds ⟨hb', mem_univ t⟩] with q hq
      exact (hG₂ hq.1 q.2).symm
  have hGi : Injective G := by
    rintro ⟨b, t⟩ ⟨b', t'⟩ h
    obtain rfl : t = t' := congrArg Prod.snd h
    by_cases hb : b ∈ e.source <;> by_cases hb' : b' ∈ e.source
    · rw [hG₁ hb, hG₁ hb'] at h
      have h' := (hbij t).1 (e.symm.injOn (hmaps t (e.map_source hb)) (hmaps t (e.map_source hb'))
        (Prod.ext_iff.1 h).1)
      rw [e.injOn hb hb' h']
    · exact absurd (show b' ∈ e.source by
        have h' : (G (b, t)).1 = b' := (congrArg Prod.fst h).trans (ite_eq_right hb')
        rw [← h', hG₁ hb]
        exact e.map_target (hmaps t (e.map_source hb))) hb'
    · exact absurd (show b ∈ e.source by
        have h' : (G (b', t)).1 = b := (congrArg Prod.fst h).symm.trans (ite_eq_right hb)
        rw [← h', hG₁ hb']
        exact e.map_target (hmaps t (e.map_source hb'))) hb
    · have h' : (G (b, t)).1 = (G (b', t)).1 := congrArg Prod.fst h
      rw [show (G (b, t)).1 = b from ite_eq_right hb,
        show (G (b', t)).1 = b' from ite_eq_right hb'] at h'
      rw [h']
  have hGs : Surjective G := by
    rintro ⟨b, t⟩
    by_cases hb : b ∈ e.source
    · obtain ⟨v, hv⟩ := (hbij t).2 (e b)
      have hvt : v ∈ e.target := by
        by_cases h : v ∈ closedBall c ρ
        · exact (hρN h).1
        · rw [← hfix t h, hv]
          exact e.map_source hb
      refine ⟨(e.symm v, t), ?_⟩
      rw [hG₁ (e.map_target hvt), e.right_inv hvt, hv, e.left_inv hb]
    · exact ⟨(b, t), Prod.ext (ite_eq_right hb) rfl⟩
  let F : B × I ≃ₜ B × I :=
    hGc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G ⟨hGi, hGs⟩)
  obtain ⟨φ, hφ, h⟩ := exists_isotopicToId_of_homeomorph (K := Nᶜ) F (fun _ => rfl) (fun b => by
    by_cases hb : b ∈ e.source
    · exact (hG₁ hb 0).trans (by rw [push_zero, e.left_inv hb])
    · exact Prod.ext (ite_eq_right hb) rfl)
    fun b hb t => hG₂ (fun ⟨v, hv, hvb⟩ => hb (hvb ▸ (hρN hv).2)) t
  refine ⟨φ, hφ, ?_⟩
  have := (h x).symm.trans (hG₁ hx 1)
  rw [push_center, add_sub_cancel, e.left_inv hy] at this
  exact (Prod.ext_iff.1 this).1

variable (E) in
include E in
/-- **Homogeneity off a closed set** `K` with connected complement: two points off `K` are
exchanged by a homeomorphism isotopic to the identity relative to `K`. -/
theorem exists_isotopicToId_move {K : Set B} (hK : IsClosed K) (hKc : IsPreconnected Kᶜ) {x y : B}
    (hx : x ∉ K) (hy : y ∉ K) : ∃ φ ∈ isotopicToId K, φ x = y := by
  refine hKc.induction₂ (fun x y => ∃ φ ∈ isotopicToId K, φ x = y) (fun x hx => ?_) ?_ ?_ hx hy
  · filter_upwards [nhdsWithin_le_nhds (eventually_exists_isotopicToId E
      (hK.isOpen_compl.mem_nhds hx))] with y ⟨φ, hφ, hxy⟩
    exact ⟨φ, by rwa [compl_compl] at hφ, hxy⟩
  · rintro x y z - - - ⟨φ, hφ, hxy⟩ ⟨ψ, hψ, hyz⟩
    exact ⟨ψ * φ, mul_mem hψ hφ, by rw [Homeomorph.mul_apply, hxy, hyz]⟩
  · rintro x y - - ⟨φ, hφ, hxy⟩
    exact ⟨φ⁻¹, inv_mem hφ, φ.symm_apply_eq.2 hxy.symm⟩

variable (E) in
include E in
/-- **Transpositions**: let `K` be a closed set such that the complement of the union of `K` with
every finite set is connected. Two points `a`, `b` off `K` are exchanged by a homeomorphism isotopic
to the identity relative to `K`. -/
theorem exists_isotopicToId_swap {K : Set B} (hK : IsClosed K)
    (hKc : ∀ F : Set B, F.Finite → IsConnected (K ∪ F)ᶜ) {a b : B} (ha : a ∉ K) (hb : b ∉ K)
    (hab : a ≠ b) : ∃ φ ∈ isotopicToId K, φ a = b ∧ φ b = a := by
  obtain ⟨c, hc⟩ := (hKc {a, b} (by simp)).nonempty
  simp only [mem_compl_iff, mem_union, mem_insert_iff, mem_singleton_iff, not_or] at hc
  obtain ⟨hcK, hca, hcb⟩ := hc
  have key {x y z : B} (hx : x ∉ K) (hy : y ∉ K) (hxz : x ≠ z) (hyz : y ≠ z) :
      ∃ φ ∈ isotopicToId K, φ x = y ∧ φ z = z := by
    obtain ⟨φ, hφ, h⟩ := exists_isotopicToId_move E (hK.union (finite_singleton z).isClosed)
      (hKc _ (finite_singleton z)).isPreconnected (x := x) (y := y) (by simp [hx, hxz])
      (by simp [hy, hyz])
    exact ⟨φ, isotopicToId_mono subset_union_left hφ, h,
      apply_eq_of_mem_isotopicToId hφ (.inr rfl)⟩
  obtain ⟨φ, hφ, h₁, h₁'⟩ := key ha hcK hab hcb
  obtain ⟨ψ, hψ, h₂, h₂'⟩ := key hb ha (Ne.symm hcb) (Ne.symm hca)
  obtain ⟨χ, hχ, h₃, h₃'⟩ := key hcK hb hca (Ne.symm hab)
  refine ⟨χ * (ψ * φ), mul_mem hχ (mul_mem hψ hφ), ?_, ?_⟩
  · rw [Homeomorph.mul_apply, Homeomorph.mul_apply, h₁, h₂', h₃]
  · rw [Homeomorph.mul_apply, Homeomorph.mul_apply, h₁', h₂, h₃']

variable (E) in
include E in
/-- **Permutations of finite sets**: let `K` be a closed set such that the complement of the union
of `K` with every finite set is connected. Every permutation of a finite set `A` off `K` is induced
by a homeomorphism isotopic to the identity relative to `K`. -/
theorem exists_isotopicToId_perm_rel {K : Set B} (hK : IsClosed K)
    (hKc : ∀ F : Set B, F.Finite → IsConnected (K ∪ F)ᶜ) {A : Set B} [Finite A]
    (hA : ∀ a ∈ A, a ∉ K) (τ : Equiv.Perm A) : ∃ φ ∈ isotopicToId K, ∀ a : A, φ a = τ a := by
  classical
  have := Fintype.ofFinite A
  induction τ using Equiv.Perm.swap_induction_on with
  | one => exact ⟨1, one_mem _, fun a => rfl⟩
  | swap_mul τ a b hab ih =>
    obtain ⟨φ, hφ, h⟩ := ih
    have hF : (A \ {(a : B), (b : B)}).Finite := A.toFinite.subset sdiff_subset
    obtain ⟨ψ, hψ, h₁, h₂⟩ := exists_isotopicToId_swap E (hK.union hF.isClosed)
      (fun F' hF' => by rw [union_assoc]; exact hKc _ (hF.union hF')) (a := a) (b := b)
      (by simp [hA a a.2]) (by simp [hA b b.2]) fun h => hab (Subtype.ext h)
    refine ⟨ψ * φ, mul_mem (isotopicToId_mono subset_union_left hψ) hφ, fun x => ?_⟩
    rw [Homeomorph.mul_apply, h, Equiv.Perm.mul_apply]
    rcases eq_or_ne (τ x) a with hx | hx
    · rw [hx, h₁, Equiv.swap_apply_left]
    rcases eq_or_ne (τ x) b with hx' | hx'
    · rw [hx', h₂, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne hx hx']
      refine apply_eq_of_mem_isotopicToId hψ (.inr ⟨(τ x).2, ?_⟩)
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨fun h => hx (Subtype.ext h), fun h => hx' (Subtype.ext h)⟩

variable (E) in
include E in
/-- **Permutations of finite sets**: in a compact connected manifold of dimension at least two every
permutation of a finite subset is induced by a homeomorphism isotopic to the identity. -/
theorem exists_isotopicToId_perm [ConnectedSpace B] (hE : 1 < Module.rank ℝ E) {A : Set B}
    [Finite A] (τ : Equiv.Perm A) :
    ∃ φ ∈ isotopicToId (∅ : Set B), ∀ a : A, φ a = τ a :=
  exists_isotopicToId_perm_rel E isClosed_empty (fun F hF => by
    rw [empty_union]
    exact isConnected_compl_of_finite_of_one_lt_rank hE hF) (fun _ _ h => h.elim) τ

end Manifold

/-! ### Extension over a collar -/

namespace BoundaryCollar

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)

open Classical in
/-- The map of `X` given by a map `G` of `B × [0, 1]` on the collar and the identity off it. -/
def extendOver (G : B × I → B × I) (x : X) : X :=
  if h : x ∈ range c.onI then c.onI (G (c.isEmbedding_onI.toHomeomorph.symm ⟨x, h⟩)) else x

theorem extendOver_onI (G : B × I → B × I) (p : B × I) :
    c.extendOver G (c.onI p) = c.onI (G p) := by
  have h : c.isEmbedding_onI.toHomeomorph.symm ⟨c.onI p, mem_range_self _⟩ = p :=
    c.isEmbedding_onI.toHomeomorph.symm_apply_eq.2 rfl
  rw [extendOver, dite_eq_left (mem_range_self _), h]

theorem extendOver_regular {G : B × I → B × I} (hG : ∀ b, G (b, 1) = (b, 1)) {x : X}
    (hx : x ∈ c.regular) : c.extendOver G x = x := by
  by_cases h : x ∈ range c.onI
  · obtain ⟨⟨b, t⟩, rfl⟩ := h
    obtain rfl := (c.onI_mem_regular_iff b t).1 hx
    rw [extendOver_onI, hG]
  · exact dite_eq_right h

theorem continuous_extendOver {G : B × I → B × I} (hG : ∀ b, G (b, 1) = (b, 1))
    (hGc : Continuous G) : Continuous (c.extendOver G) := by
  rw [← continuousOn_univ, ← c.regular_union_range]
  refine ContinuousOn.union_of_isClosed ?_ ?_ c.isClosed_regular c.isClosed_range_onI
  · exact continuousOn_id.congr fun x hx => c.extendOver_regular hG hx
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (c.onI.continuous.comp (hGc.comp
      c.isEmbedding_onI.toHomeomorph.symm.continuous)).congr fun x => ?_
    rw [domRestrict_apply, extendOver, dite_eq_left (show x.1 ∈ range c.onI from x.2)]
    rfl

theorem extendOver_comp {G G' : B × I → B × I} (h : LeftInverse G' G)
    (hG : ∀ b, G (b, 1) = (b, 1)) (hG' : ∀ b, G' (b, 1) = (b, 1)) :
    LeftInverse (c.extendOver G') (c.extendOver G) := fun x => by
  by_cases hx : x ∈ range c.onI
  · obtain ⟨p, rfl⟩ := hx
    rw [extendOver_onI, extendOver_onI, h]
  · have hx' : x ∈ c.regular := by
      by_contra h'
      exact hx (c.mem_range_of_notMem_regular h')
    rw [c.extendOver_regular hG hx', c.extendOver_regular hG' hx']

/-- **Extension over a collar**: a homeomorphism of `B` isotopic to the identity extends to a
homeomorphism of `X`. -/
theorem exists_extend {φ : B ≃ₜ B} (hφ : φ ∈ isotopicToId (∅ : Set B)) :
    ∃ Φ : X ≃ₜ X, ∀ b, Φ (c.bottom b) = c.bottom (φ b) := by
  obtain ⟨F, hF, hF₀, hF₁, -⟩ := hφ
  let r : B × I ≃ₜ B × I := (Homeomorph.refl B).prodCongr symmHomeomorph
  have hr (b : B) (t : I) : r (b, t) = (b, σ t) := rfl
  let G : B × I ≃ₜ B × I := r.trans (F.trans r)
  have hG (b : B) (t : I) : G (b, t) = r (F (b, σ t)) := rfl
  have hG₁ (b : B) : G (b, 1) = (b, 1) := by rw [hG, symm_one, hF₀, hr, symm_zero]
  have hG₁' (b : B) : G.symm (b, 1) = (b, 1) := by rw [G.symm_apply_eq, hG₁]
  have hG₀ (b : B) : G (b, 0) = (φ b, 0) := by rw [hG, symm_zero, hF₁, hr, symm_one]
  have hb (b : B) : c.bottom b = c.onI (b, 0) := rfl
  refine ⟨{ toFun := c.extendOver G
            invFun := c.extendOver G.symm
            left_inv := c.extendOver_comp G.symm_apply_apply hG₁ hG₁'
            right_inv := c.extendOver_comp G.apply_symm_apply hG₁' hG₁
            continuous_toFun := c.continuous_extendOver hG₁ G.continuous
            continuous_invFun := c.continuous_extendOver hG₁' G.symm.continuous }, fun b => ?_⟩
  change c.extendOver G (c.bottom b) = c.bottom (φ b)
  rw [hb, extendOver_onI, hG₀, hb]

end BoundaryCollar

end TopComb
