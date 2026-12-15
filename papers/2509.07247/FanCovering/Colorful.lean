module

public import FanCovering.Triangulation
public import TopComb.Simplicial.FineSubdivision
public import TopComb.Index.TopologicalHall
public import TopComb.Coupled.Coindex

@[expose] public section

/-!
# The colorful covering theorem

Theorem 2.6 and Remark 2.7(2) of arXiv:2509.07247. The sphere `S^{e+1}` is modelled by the
boundary `∂◇` of the crosspolytope (`TopologicalHall.crossCx`), with the sign exchange as a
simplicial `ℤˣ`-action, the odd map `crossSphere : |∂◇| → S^{e+1}` and the odd radial map
`TopologicalHall.crossPoint : S^{e+1} → |∂◇|`. A fine equivariant subdivision `L` of `∂◇` (lib
`hasFineSubdivision`) is subdivided once more; a vertex of the barycentric subdivision is a face
`F` of `L`, and it uses the covering `|F| − 1`, with an index `i` and a sign such that the
barycenter of `F`, or its antipode, lies in `A_i^{(|F|−1)}`, chosen oddly on the pairs `±F`
(`exists_odd_choice`). The linear extension of the labels is odd, so it has a zero
(Borsuk–Ulam); the faces of the chain that carries the zero have pairwise different sizes, so
every covering is used at most once, and the zero splits the chain into two parts with
intersecting convex hulls. The barycenters lie in one small simplex of `L`, and small simplices
meet no family of closed sets with empty intersection (`exists_sep`).
-/

noncomputable section

open Finset TopComb TopComb.Examples AbstractSimplicialComplex TopComb.TopologicalHall
open TopComb.FineSubdivision TauCeti TauCeti.SetLike

attribute [local instance] Classical.decEq Classical.propDecidable

namespace FanCovering

/-! ### The crosspolytope boundary as a `ℤˣ`-complex -/

/-- The exchange of signs by `−1`. -/
def swapSmul {n : ℕ} (u : ℤˣ) (l : Fin n ⊕ Fin n) : Fin n ⊕ Fin n := if u = 1 then l else l.swap

/-- `±1` acts on the vertices `[n] ⊕ [n]` of the crosspolytope boundary, `−1` exchanging the
signs. -/
@[instance_reducible] def swapAction (n : ℕ) : MulAction ℤˣ (Fin n ⊕ Fin n) where
  smul := swapSmul
  one_smul l := by show swapSmul 1 l = l; simp [swapSmul]
  mul_smul u v l := by
    show swapSmul (u * v) l = swapSmul u (swapSmul v l)
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp [swapSmul]

attribute [local instance] swapAction

theorem neg_one_smul_vert {n : ℕ} (l : Fin n ⊕ Fin n) : (-1 : ℤˣ) • l = l.swap := by
  show swapSmul (-1) l = l.swap
  simp [swapSmul]

theorem one_smul_vert {n : ℕ} (l : Fin n ⊕ Fin n) : (1 : ℤˣ) • l = l := one_smul _ l

instance (n : ℕ) : (crossCx n).IsSimplicialAction ℤˣ where
  smul_mem u σ hσ := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · convert hσ using 1
      ext l
      simp
    · convert image_swap_mem_crossCx hσ using 1
      ext l
      simp [neg_one_smul_vert, Finset.mem_image]

theorem card_le_of_mem_crossCx {n : ℕ} {σ : Finset (Fin n ⊕ Fin n)} (hσ : σ ∈ crossCx n) :
    σ.card ≤ n := by
  obtain ⟨-, hd⟩ := hσ
  rw [← card_toLeft_add_card_toRight, ← card_union_of_disjoint hd]
  exact (card_le_univ _).trans_eq (Fintype.card_fin n)

/-- On `|∂◇|`, the action of `−1` is the antipodal involution. -/
theorem neg_one_smul_cross {n : ℕ} (p : (crossCx n).Realization) :
    let _ := (crossCx n).realizationMulAction ℤˣ
    (-1 : ℤˣ) • p = (crossInvolution n).N p := by
  intro _
  refine Subtype.ext (Finsupp.ext fun l => ?_)
  rw [realizationMulAction_smul_val]
  change _ = ((swapMap _ _).realizationMap p).1 l
  rw [swapMap_val]
  have hf : (fun l : Fin n ⊕ Fin n => (-1 : ℤˣ) • l) = Sum.swap := funext neg_one_smul_vert
  rw [hf]
  conv_lhs => rw [← Sum.swap_swap l]
  exact Finsupp.mapDomain_apply_of_injective Sum.swap_leftInverse.injective _ _

/-! ### The odd map `|∂◇| → S^{e+1}` -/

/-- The coordinates `x_{(i,+)} − x_{(i,−)}` of a point of `|∂◇|`. -/
def crossVec {n : ℕ} (p : (crossCx n).Realization) : Fin n → ℝ :=
  fun i => p.1 (Sum.inl i) - p.1 (Sum.inr i)

theorem crossVec_ne_zero {n : ℕ} (p : (crossCx n).Realization) : crossVec p ≠ 0 := by
  obtain ⟨⟨l, hl⟩, hd⟩ := support_mem _ p
  intro h0
  rcases l with i | i
  · have hr : Sum.inr i ∉ p.1.support := fun hr =>
      Finset.disjoint_left.1 hd (Finset.mem_toLeft.2 hl) (Finset.mem_toRight.2 hr)
    have := congrFun h0 i
    simp only [crossVec, Pi.zero_apply, Finsupp.notMem_support_iff.1 hr, sub_zero] at this
    exact Finsupp.mem_support_iff.1 hl this
  · have hr : Sum.inl i ∉ p.1.support := fun hr =>
      Finset.disjoint_left.1 hd (Finset.mem_toLeft.2 hr) (Finset.mem_toRight.2 hl)
    have := congrFun h0 i
    simp only [crossVec, Pi.zero_apply, Finsupp.notMem_support_iff.1 hr, zero_sub,
      neg_eq_zero] at this
    exact Finsupp.mem_support_iff.1 hl this

theorem crossVec_neg {n : ℕ} (p : (crossCx n).Realization) :
    let _ := (crossCx n).realizationMulAction ℤˣ
    crossVec ((-1 : ℤˣ) • p) = -crossVec p := by
  intro _
  funext i
  rw [neg_one_smul_cross]
  change ((swapMap _ _).realizationMap p).1 _ - ((swapMap _ _).realizationMap p).1 _ = _
  rw [swapMap_val, swapMap_val]
  simp [crossVec]

theorem continuous_crossVec {n : ℕ} : Continuous (crossVec (n := n)) :=
  continuous_pi fun _ => (((continuous_apply _).comp (continuous_realization_coe _)).sub
    ((continuous_apply _).comp (continuous_realization_coe _)))

/-- The odd map `|∂◇_{n+1}| → Sⁿ`, `x ↦ z / ‖z‖` with `zᵢ = x_{(i,+)} − x_{(i,−)}`. -/
def crossSphere {n : ℕ} (p : (crossCx (n + 1)).Realization) : Sphere n :=
  ⟨‖WithLp.toLp 2 (crossVec p)‖⁻¹ • WithLp.toLp 2 (crossVec p), by
    have h : WithLp.toLp 2 (crossVec p) ≠ 0 := fun h =>
      crossVec_ne_zero p (by simpa using congrArg WithLp.ofLp h)
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

theorem continuous_crossSphere {n : ℕ} : Continuous (crossSphere (n := n)) := by
  have hc : Continuous fun p : (crossCx (n + 1)).Realization => WithLp.toLp 2 (crossVec p) :=
    (PiLp.continuous_toLp 2 _).comp continuous_crossVec
  refine Continuous.subtype_mk ((hc.norm.inv₀ fun p => ?_).smul hc) _
  have h : WithLp.toLp 2 (crossVec p) ≠ 0 := fun h =>
    crossVec_ne_zero p (by simpa using congrArg WithLp.ofLp h)
  exact norm_ne_zero_iff.2 h

theorem crossSphere_neg {n : ℕ} (p : (crossCx (n + 1)).Realization) :
    let _ := (crossCx (n + 1)).realizationMulAction ℤˣ
    crossSphere ((-1 : ℤˣ) • p) = -crossSphere p := by
  intro _
  apply Subtype.ext
  simp only [crossSphere, crossVec_neg]
  rw [show WithLp.toLp 2 (-crossVec p) = -WithLp.toLp 2 (crossVec p) from rfl, norm_neg,
    smul_neg]
  rfl

/-! ### Odd choices of labels -/

/-- Choices on the orbits of a free action. -/
theorem exists_orbit_choice {Γ Φ κ : Type*} [Group Γ] [MulAction Γ Φ]
    (hfree : ∀ (g : Γ) (F : Φ), g • F = F → g = 1) (Q : Φ → κ → Prop)
    (hQ : ∀ F, ∃ i, ∃ g : Γ, Q (g • F) i) :
    ∃ (idx : Φ → κ) (h : Φ → Γ), (∀ (g : Γ) (F : Φ), idx (g • F) = idx F) ∧
      (∀ (g : Γ) (F : Φ), h (g • F) = h F * g⁻¹) ∧ ∀ F, Q (h F • F) (idx F) := by
  let r : Φ → Φ := fun F => (Quotient.mk (MulAction.orbitRel Γ Φ) F).out
  have hrg : ∀ (g : Γ) (F : Φ), r (g • F) = r F := fun g F => by
    simp only [r]
    rw [Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit F g))]
  have hr : ∀ F, ∃ k : Γ, k • r F = F := fun F => by
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.mk_out (s := MulAction.orbitRel Γ Φ) F)
    exact ⟨g⁻¹, by rw [inv_smul_eq_iff]; exact hg.symm⟩
  have huniq : ∀ (k k' : Γ) R, k • R = k' • R → k = k' := fun k k' R hk => by
    have := hfree (k'⁻¹ * k) R (by rw [mul_smul, hk, inv_smul_smul])
    rw [inv_mul_eq_one] at this
    exact this.symm
  choose k hk using hr
  choose i g hig using fun R => hQ R
  have hkg : ∀ (g' : Γ) (F : Φ), k (g' • F) = g' * k F := fun g' F =>
    huniq _ _ (r F) (by rw [← hrg g' F, hk, mul_smul, hrg g' F, hk])
  refine ⟨fun F => i (r F), fun F => g (r F) * (k F)⁻¹, fun g' F => by simp only [hrg],
    fun g' F => by dsimp only; rw [hrg, hkg, mul_inv_rev, mul_assoc], fun F => ?_⟩
  have : (g (r F) * (k F)⁻¹) • F = g (r F) • r F := by
    rw [mul_smul]
    congr 1
    rw [inv_smul_eq_iff, hk]
  rw [this]
  exact hig _

/-- On a set with a free involution `ν`, a relation `Q` with `Q F i ∨ Q (ν F) i` for some `i`
has an odd choice: an index `idx F` and a sign `pos F` with `idx (ν F) = idx F`,
`pos (ν F) ↔ ¬ pos F`, `Q F (idx F)` when `pos F` and `Q (ν F) (idx F)` otherwise
(`exists_orbit_choice` for `ℤˣ` acting by `ν`). -/
theorem exists_odd_choice {Φ κ : Type*} (ν : Φ → Φ) (hν : ∀ F, ν (ν F) = F)
    (hfree : ∀ F, ν F ≠ F) (Q : Φ → κ → Prop) (hQ : ∀ F, ∃ i, Q F i ∨ Q (ν F) i) :
    ∃ (idx : Φ → κ) (pos : Φ → Prop), (∀ F, idx (ν F) = idx F) ∧ (∀ F, pos (ν F) ↔ ¬ pos F) ∧
      (∀ F, pos F → Q F (idx F)) ∧ ∀ F, ¬ pos F → Q (ν F) (idx F) := by
  let _ : MulAction ℤˣ Φ :=
    { smul := fun u F => if u = 1 then F else ν F
      one_smul := fun F => by show (if (1 : ℤˣ) = 1 then F else ν F) = F; simp
      mul_smul := fun u v F => by
        show (if u * v = 1 then F else ν F) = if u = 1 then (if v = 1 then F else ν F)
          else ν (if v = 1 then F else ν F)
        rcases Int.units_eq_one_or u with rfl | rfl <;>
          rcases Int.units_eq_one_or v with rfl | rfl <;> simp [hν] }
  have hsmul : ∀ (u : ℤˣ) F, u • F = if u = 1 then F else ν F := fun _ _ => rfl
  have hneg : ∀ F, (-1 : ℤˣ) • F = ν F := fun F => by simp [hsmul]
  obtain ⟨idx, h, hidx, hh, hQh⟩ := exists_orbit_choice (Γ := ℤˣ)
    (fun g F hg => by
      rcases Int.units_eq_one_or g with rfl | rfl
      · rfl
      · exact absurd (hneg F ▸ hg) (hfree F))
    Q fun F => by
      obtain ⟨i, hi | hi⟩ := hQ F
      · exact ⟨i, 1, by rwa [one_smul]⟩
      · exact ⟨i, -1, by rwa [hneg]⟩
  refine ⟨idx, fun F => h F = 1, fun F => by rw [← hneg, hidx], fun F => ?_, fun F hF => ?_,
    fun F hF => ?_⟩
  · show h ((-1 : ℤˣ) • F) = 1 ↔ ¬ h F = 1
    rw [hh]
    rcases Int.units_eq_one_or (h F) with h1 | h1 <;> rw [h1] <;> simp
  · have := hQh F
    rwa [hF, one_smul] at this
  · have := hQh F
    rwa [(Int.units_eq_one_or (h F)).resolve_left hF, hneg] at this

/-! ### The colorful theorem -/

variable {e M : ℕ}

/-- The colorful Radon condition for coverings `S ⊔ T ⊆ [e + 2]` with an index `ι j` each:
`conv{x_{ι j}^{(j)} | j ∈ S} ∩ conv{x_{ι j}^{(j)} | j ∈ T} ≠ ∅`. -/
def ColorfulRadon (x : Fin (e + 2) → Fin (M + 1) → Fin e → ℝ) (S T : Finset (Fin (e + 2)))
    (ι : Fin (e + 2) → Fin (M + 1)) : Prop :=
  Disjoint S T ∧ (convexHull ℝ ((fun j => x j (ι j)) '' S) ∩
    convexHull ℝ ((fun j => x j (ι j)) '' T)).Nonempty

theorem ColorfulRadon.nonempty {x : Fin (e + 2) → Fin (M + 1) → Fin e → ℝ}
    {S T : Finset (Fin (e + 2))} {ι : Fin (e + 2) → Fin (M + 1)} (h : ColorfulRadon x S T ι) :
    S.Nonempty := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · obtain ⟨-, p, hp, -⟩ := h
    rw [hS, coe_empty, Set.image_empty, convexHull_empty] at hp
    exact hp.elim
  · exact hS

/-- **Theorem 2.6**, in the form of the proof (Remark 2.7(2) without genericity). Let
`A_0^{(j)}, …, A_M^{(j)} ⊆ S^{e+1}` be closed with `⋃_i (A_i^{(j)} ∪ −A_i^{(j)}) = S^{e+1}` for
each `j ∈ [e + 2]` and let
`x_0^{(j)}, …, x_M^{(j)} ∈ ℝᵉ`. Then there are disjoint `S, T ⊆ [e + 2]` and indices `ι j` with
`conv{x_{ι j}^{(j)} | j ∈ S} ∩ conv{x_{ι j}^{(j)} | j ∈ T} ≠ ∅` and
`⋂_{j ∈ S} A_{ι j}^{(j)} ∩ ⋂_{j ∈ T} (−A_{ι j}^{(j)}) ≠ ∅`. -/
theorem colorful_pattern (A : Fin (e + 2) → Fin (M + 1) → Set (Sphere (e + 1)))
    (hA : ∀ j i, IsClosed (A j i)) (hcov : ∀ j y, ∃ i, y ∈ A j i ∨ -y ∈ A j i)
    (x : Fin (e + 2) → Fin (M + 1) → Fin e → ℝ) :
    ∃ (S T : Finset (Fin (e + 2))) (ι : Fin (e + 2) → Fin (M + 1)), ColorfulRadon x S T ι ∧
      ∃ y, (∀ j ∈ S, y ∈ A j (ι j)) ∧ ∀ j ∈ T, -y ∈ A j (ι j) := by
  let K := crossCx (e + 2)
  let _ := K.realizationMulAction ℤˣ
  have : CompactSpace K.Realization :=
    (compactSpace_realization_iff_finite K).mpr inferInstance
  by_contra hno
  -- the patterns, and the closed sets on `|∂◇|` of a pattern
  let α := {a : Finset (Fin (e + 2)) × Finset (Fin (e + 2)) × (Fin (e + 2) → Fin (M + 1)) //
    ColorfulRadon x a.1 a.2.1 a.2.2}
  let τ : α → Type := fun a => {j // j ∈ a.1.1 ∪ a.1.2.1}
  let B : (a : α) → τ a → Set K.Realization := fun a t =>
    if t.1 ∈ a.1.1 then crossSphere ⁻¹' A t.1 (a.1.2.2 t.1)
    else (fun z => -crossSphere z) ⁻¹' A t.1 (a.1.2.2 t.1)
  have hB : ∀ a t, IsClosed (B a t) := fun a t => by
    simp only [B]
    split_ifs
    · exact (hA t.1 _).preimage continuous_crossSphere
    · exact (hA t.1 _).preimage continuous_crossSphere.neg
  have hBe : ∀ a, ⋂ t, B a t = ∅ := fun a => by
    refine Set.eq_empty_of_forall_notMem fun z hz => hno ⟨a.1.1, a.1.2.1, a.1.2.2, a.2,
      crossSphere z, fun j hj => ?_, fun j hj => ?_⟩
    · have := Set.mem_iInter.1 hz ⟨j, mem_union_left _ hj⟩
      simpa [B, hj] using this
    · have hj' : j ∉ a.1.1 := fun h => disjoint_left.1 a.2.1 h hj
      have := Set.mem_iInter.1 hz ⟨j, mem_union_right _ hj⟩
      simpa [B, hj'] using this
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_forall_of_antitone (α := α)
    (fun δ a => ∀ y : τ a → K.Realization, (∀ t, y t ∈ B a t) →
      ¬ ∀ t t' v, |(y t).1 v - (y t').1 v| < δ)
    (fun a δ δ' hδ h y hy hs => h y hy fun t t' v => (hs t t' v).trans_le hδ)
    (fun a => by
      have : Nonempty (τ a) := by
        obtain ⟨j, hj⟩ := a.2.nonempty
        exact ⟨⟨j, mem_union_left _ hj⟩⟩
      exact exists_sep _ (hB a) (hBe a))
  -- a fine equivariant subdivision
  obtain ⟨W, L, i₁, i₂, Λ, h, hΛ, heq, hD, hmesh⟩ :=
    hasFineSubdivision (G := ℤˣ) (K := K) (D := e + 2) (by omega)
      (fun σ hσ => card_le_of_mem_crossCx hσ) (ε := δ / 2) (by positivity)
  let _ := L.realizationMulAction ℤˣ
  let _ := L.faceMulAction ℤˣ
  have _ := IsSimplicialAction.barycentricSubdivision (K := L) (G := ℤˣ)
  let _ := L.barycentricSubdivision.realizationMulAction ℤˣ
  have : CompactSpace L.Realization := h.symm.compactSpace
  have : Finite W := (compactSpace_realization_iff_finite L).mp inferInstance
  have : Fintype (Face L) := Fintype.ofFinite _
  -- barycenters of faces of `L`, as points of `|∂◇|` and of the sphere
  let z : Face L → K.Realization := fun F =>
    h ⟨L.faceBarycenter F, faceBarycenter_mem_realization L F.2⟩
  have hz : ∀ (g : ℤˣ) F, z (g • F) = g • z F := fun g F => by
    show h _ = g • h _
    rw [← heq]
    congr 1
    apply Subtype.ext
    rw [realizationMulAction_smul_val]
    exact L.faceBarycenter_smul g F
  have hsmall : ∀ (G' : Face L) (F F' : Face L), F.1 ⊆ G'.1 → F'.1 ⊆ G'.1 →
      ∀ v, |(z F).1 v - (z F').1 v| < δ := by
    intro G' F F' hF hF' v
    simp only [z, hΛ]
    rw [faceBarycenter_apply_eq_bary, faceBarycenter_apply_eq_bary]
    refine lt_of_le_of_lt (abs_bary_sub_bary_le _ (L.isRelLowerSet_faces.prop_of_mem F.2)
      (L.isRelLowerSet_faces.prop_of_mem F'.2) hF hF' fun a ha b hb =>
        hmesh G'.1 G'.2 a ha b hb v) ?_
    linarith
  let w : Face L → Sphere (e + 1) := fun F => crossSphere (z F)
  have hw : ∀ F, w ((-1 : ℤˣ) • F) = -w F := fun F => by
    simp only [w, hz]
    exact crossSphere_neg _
  -- the covering of a face: its size minus one
  have hcardF : ∀ F : Face L, F.1.card - 1 < e + 2 := fun F => by
    have := (L.isRelLowerSet_faces.prop_of_mem F.2).card_pos
    have := hD F.1 F.2
    omega
  let jF : Face L → Fin (e + 2) := fun F => ⟨F.1.card - 1, hcardF F⟩
  have hjF : ∀ (g : ℤˣ) F, jF (g • F) = jF F := fun g F => by
    simp only [jF, faceMulAction_smul_val, card_map]
  have hfreeF : ∀ F : Face L, (-1 : ℤˣ) • F ≠ F := fun F h => by
    have := hw F
    rw [h] at this
    exact Coupled.sphere_ne_neg _ this
  have hνν : ∀ F : Face L, (-1 : ℤˣ) • (-1 : ℤˣ) • F = F := fun F => by
    rw [smul_smul]; simp
  obtain ⟨idx, pos, hidx, hpos, hposA, hnegA⟩ := exists_odd_choice (fun F : Face L => (-1 : ℤˣ) • F)
    hνν hfreeF (fun F i => w F ∈ A (jF F) i) fun F => by
      obtain ⟨i, hi⟩ := hcov (jF F) (w F)
      refine ⟨i, hi.imp id fun h => ?_⟩
      simp only [hw, hjF]
      exact h
  let lab : Face L → (Fin e → ℝ) × ℝ := fun F =>
    if pos F then (x (jF F) (idx F), 1) else (-x (jF F) (idx F), -1)
  have hlab : ∀ F, lab ((-1 : ℤˣ) • F) = -lab F := fun F => by
    simp only [lab, hjF, hidx]
    by_cases h : pos F
    · rw [ite_eq_right ((hpos F).1 · h), ite_eq_left h]; simp
    · rw [ite_eq_left ((hpos F).2 h), ite_eq_right h]; simp
  -- the odd linear extension on `|sd L|` and Borsuk–Ulam
  let Fs : L.barycentricSubdivision.Realization → (Fin e → ℝ) × ℝ := fun y =>
    ∑ F, y.1 F • lab F
  have hFc : Continuous Fs := continuous_finsetSum _ fun F _ =>
    ((continuous_apply F).comp (continuous_realization_coe _)).smul continuous_const
  have hFo : ∀ y, Fs ((-1 : ℤˣ) • y) = -Fs y := fun y => by
    simp only [Fs]
    rw [realizationMulAction_smul_val]
    have hsum : ∀ g : Face L →₀ ℝ, ∑ F, g F • lab F = g.sum fun F a => a • lab F := fun g =>
      (Finsupp.sum_fintype g (fun F a => a • lab F) fun _ => zero_smul _ _).symm
    rw [hsum, hsum, Finsupp.sum_mapDomain_index (h := fun F a => a • lab F)
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
    simp only [hlab, smul_neg, Finsupp.sum, sum_neg_distrib]
  let sdH := L.barycentricSubdivisionRealizationHomeomorph
  let Gm : Sphere (e + 1) → Fin (e + 1) → ℝ := fun q =>
    snocMap (Fs (sdH.symm (h.symm (crossPoint q))))
  have hGc : Continuous Gm := continuous_snocMap.comp
    (hFc.comp (sdH.symm.continuous.comp (h.symm.continuous.comp continuous_crossPoint)))
  have hhs : ∀ p : K.Realization, h.symm ((-1 : ℤˣ) • p) = (-1 : ℤˣ) • h.symm p := fun p => by
    apply h.injective
    rw [heq, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  have hGo : ∀ q, Gm (-q) = -Gm q := fun q => by
    simp only [Gm]
    rw [crossPoint_neg, ← neg_one_smul_cross, hhs,
      L.barycentricSubdivisionRealizationHomeomorph_symm_smul, hFo, snocMap_neg]
  obtain ⟨q, hq⟩ := BorsukUlam.exists_zero_of_odd le_rfl hGc hGo
  set y := sdH.symm (h.symm (crossPoint q))
  have hF0 : Fs y = 0 := snocMap_eq_zero hq
  -- the chain carrying the zero
  set σ := y.1.support with hσdef
  have hσ : σ ∈ L.barycentricSubdivision := support_mem _ y
  obtain ⟨G', -, hG'⟩ : ∃ G' ∈ σ, ∀ F ∈ σ, F.1 ⊆ G'.1 := by
    obtain ⟨G', hG', hmax⟩ := exists_max_image σ (fun F : Face L => F.1.card)
      ((L.barycentricSubdivision.isRelLowerSet_faces.prop_of_mem hσ))
    refine ⟨G', hG', fun F hF => ?_⟩
    rcases PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision hσ hF hG'
      with hs | hs
    · exact hs
    · exact (eq_of_subset_of_card_le hs (hmax F hF)) ▸ subset_refl _
  have hcard_inj : ∀ F ∈ σ, ∀ F' ∈ σ, jF F = jF F' → F = F' := by
    intro F hF F' hF' hj
    have h1 := (L.isRelLowerSet_faces.prop_of_mem F.2).card_pos
    have h2 := (L.isRelLowerSet_faces.prop_of_mem F'.2).card_pos
    have hc : F.1.card = F'.1.card := by
      have := congrArg Fin.val hj
      simp only [jF] at this
      omega
    apply Subtype.ext
    rcases PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision hσ hF hF'
      with hs | hs
    · exact eq_of_subset_of_card_le hs hc.ge
    · exact (eq_of_subset_of_card_le hs hc.le).symm
  -- the zero splits the chain into the positive and the negative labels
  let xx : Face L → Fin e → ℝ := fun F => x (jF F) (idx F)
  set P := σ.filter fun F => pos F with hP
  set N := σ.filter fun F => ¬ pos F with hN
  have hlabP : ∀ F, pos F → lab F = (xx F, 1) := fun F hv => by
    simp only [lab]; rw [ite_eq_left hv]
  have hlabN : ∀ F, ¬ pos F → lab F = (-xx F, -1) := fun F hv => by
    simp only [lab]; rw [ite_eq_right hv]
  have hsplit : Fs y = ∑ F ∈ P, y.1 F • lab F + ∑ F ∈ N, y.1 F • lab F := by
    rw [sum_filter_add_sum_filter_not]
    exact (sum_subset (subset_univ _) fun F _ hF => by
      rw [Finsupp.notMem_support_iff.1 hF, zero_smul]).symm
  have hPs : ∑ F ∈ P, y.1 F • lab F = (∑ F ∈ P, y.1 F • xx F, ∑ F ∈ P, y.1 F) := by
    rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
    exact ⟨sum_congr rfl fun F hF => by rw [hlabP F (mem_filter.1 hF).2]; rfl,
      sum_congr rfl fun F hF => by rw [hlabP F (mem_filter.1 hF).2]; simp⟩
  have hNs : ∑ F ∈ N, y.1 F • lab F = (-∑ F ∈ N, y.1 F • xx F, -∑ F ∈ N, y.1 F) := by
    rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, ← sum_neg_distrib, ← sum_neg_distrib]
    exact ⟨sum_congr rfl fun F hF => by rw [hlabN F (mem_filter.1 hF).2]; simp,
      sum_congr rfl fun F hF => by rw [hlabN F (mem_filter.1 hF).2]; simp⟩
  rw [hsplit, hPs, hNs, Prod.mk_add_mk, Prod.mk_eq_zero] at hF0
  obtain ⟨hx0, hs0⟩ := hF0
  have hsum1 : ∑ F ∈ P, y.1 F + ∑ F ∈ N, y.1 F = 1 := by
    rw [sum_filter_add_sum_filter_not, ← Realization.sum_eq_one _ y, Finsupp.sum]
    rfl
  have hPpos : 0 < ∑ F ∈ P, y.1 F := by linarith
  have hNpos : 0 < ∑ F ∈ N, y.1 F := by linarith
  have hnn : ∀ F, 0 ≤ y.1 F := Realization.nonneg _ y
  have hcP : P.centerMass (fun F => y.1 F) xx ∈ convexHull ℝ (xx '' P) :=
    P.centerMass_mem_convexHull (fun F _ => hnn F) hPpos
      fun F hF => Set.mem_image_of_mem _ (mem_coe.2 hF)
  have hcN : P.centerMass (fun F => y.1 F) xx ∈ convexHull ℝ (xx '' N) := by
    have hc : P.centerMass (fun F => y.1 F) xx = N.centerMass (fun F => y.1 F) xx := by
      simp only [centerMass]
      rw [show ∑ F ∈ P, y.1 F = ∑ F ∈ N, y.1 F by linarith,
        show ∑ F ∈ P, y.1 F • xx F = ∑ F ∈ N, y.1 F • xx F by
          rw [← sub_eq_zero]; rw [← hx0]; abel]
    rw [hc]
    exact N.centerMass_mem_convexHull (fun F _ => hnn F) hNpos
      fun F hF => Set.mem_image_of_mem _ (mem_coe.2 hF)
  -- the coverings used, with their indices
  let ι : Fin (e + 2) → Fin (M + 1) := fun j =>
    if hj : ∃ F ∈ σ, jF F = j then idx hj.choose else 0
  have hι : ∀ F ∈ σ, ι (jF F) = idx F := fun F hF => by
    have hj : ∃ F' ∈ σ, jF F' = jF F := ⟨F, hF, rfl⟩
    simp only [ι, hj, dite_true]
    rw [hcard_inj _ hj.choose_spec.1 F hF hj.choose_spec.2]
  have hPσ : P ⊆ σ := filter_subset _ _
  have hNσ : N ⊆ σ := filter_subset _ _
  have hPN : Disjoint P N := disjoint_filter_filter_not _ _ _
  have hST : Disjoint (P.image jF) (N.image jF) := by
    rw [disjoint_left]
    intro j hj hj'
    obtain ⟨F, hF, rfl⟩ := mem_image.1 hj
    obtain ⟨F', hF', hFF'⟩ := mem_image.1 hj'
    exact disjoint_left.1 hPN hF (hcard_inj F' (hNσ hF') F (hPσ hF) hFF' ▸ hF')
  have himg : ∀ Q ⊆ σ, (fun j => x j (ι j)) '' ↑(Q.image jF) = xx '' ↑Q := fun Q hQ => by
    rw [coe_image, Set.image_image]
    refine Set.image_congr fun F hF => ?_
    simp only [xx, hι F (hQ (mem_coe.1 hF))]
  let a : α := ⟨(P.image jF, N.image jF, ι), hST, P.centerMass (fun F => y.1 F) xx,
    by rw [himg P hPσ]; exact hcP, by rw [himg N hNσ]; exact hcN⟩
  have hpick : ∀ t : τ a, ∃ F ∈ σ, jF F = t.1 ∧ (F ∈ P ↔ t.1 ∈ P.image jF) := fun t => by
    rcases mem_union.1 t.2 with hS | hT
    · obtain ⟨F, hF, hFt⟩ := mem_image.1 hS
      exact ⟨F, hPσ hF, hFt, iff_of_true hF hS⟩
    · obtain ⟨F, hF, hFt⟩ := mem_image.1 hT
      exact ⟨F, hNσ hF, hFt, iff_of_false (disjoint_right.1 hPN hF)
        (disjoint_right.1 hST hT)⟩
  choose Ft hFtσ hFtj hFtP using hpick
  refine hsep a (fun t => z (Ft t)) (fun t => ?_) fun t t' v =>
    hsmall G' _ _ (hG' _ (hFtσ t)) (hG' _ (hFtσ t')) v
  have hjt := hFtj t
  have hit : ι t.1 = idx (Ft t) := by rw [← hjt]; exact hι _ (hFtσ t)
  simp only [B]
  split_ifs with hS
  · have hmem := hposA _ (mem_filter.1 ((hFtP t).2 hS)).2
    change crossSphere (z (Ft t)) ∈ A t.1 (ι t.1)
    rw [hit, ← hjt]
    exact hmem
  · have hmem : ¬ pos (Ft t) := fun hm => hS ((hFtP t).1 (mem_filter.2 ⟨hFtσ t, hm⟩))
    have := hnegA _ hmem
    simp only [hw, hjF] at this
    change -crossSphere (z (Ft t)) ∈ A t.1 (ι t.1)
    rw [hit, ← hjt]
    exact this

/-- The coverings are cross-disjoint: `A_i^{(j)} ∩ (−A_i^{(ℓ)}) = ∅` for `j ≠ ℓ`. -/
def CrossDisjoint {k n : ℕ} (A : Fin k → Fin (M + 1) → Set (Sphere n)) : Prop :=
  ∀ i j ℓ, j ≠ ℓ → ∀ y, y ∈ A j i → -y ∉ A ℓ i

/-- **Theorem 2.6** for different point sets `X^{(j)}`. Let `A_0^{(j)}, …, A_M^{(j)} ⊆ S^{e+1}`
(`j ∈ [e + 2]`) be closed with `A_i^{(j)} ∩ (−A_i^{(ℓ)}) = ∅` for `j ≠ ℓ` and
`⋃_i (A_i^{(j)} ∪ −A_i^{(j)}) = S^{e+1}` for every `j`, and let
`x_0^{(j)}, …, x_M^{(j)} ∈ ℝᵉ`. Then there are disjoint `S, T ⊆ [e + 2]` and indices `ι j`, with
`ι(S)` and `ι(T)` disjoint, such that `conv{x_{ι j}^{(j)} | j ∈ S} ∩ conv{x_{ι j}^{(j)} | j ∈ T}`
and `⋂_{j ∈ S} A_{ι j}^{(j)} ∩ ⋂_{j ∈ T} (−A_{ι j}^{(j)})` are nonempty. Theorem 2.6 of
arXiv:2509.07247, with the coverings `j` in place of the indices `i`. -/
theorem theorem_2_6 (A : Fin (e + 2) → Fin (M + 1) → Set (Sphere (e + 1)))
    (hA : ∀ j i, IsClosed (A j i)) (hcov : ∀ j y, ∃ i, y ∈ A j i ∨ -y ∈ A j i)
    (hC : CrossDisjoint A)
    (x : Fin (e + 2) → Fin (M + 1) → Fin e → ℝ) :
    ∃ (S T : Finset (Fin (e + 2))) (ι : Fin (e + 2) → Fin (M + 1)), ColorfulRadon x S T ι ∧
      Disjoint (S.image ι) (T.image ι) ∧
      ∃ y, (∀ j ∈ S, y ∈ A j (ι j)) ∧ ∀ j ∈ T, -y ∈ A j (ι j) := by
  obtain ⟨S, T, ι, hR, y, hyS, hyT⟩ := colorful_pattern A hA hcov x
  refine ⟨S, T, ι, hR, disjoint_left.2 fun i hi hi' => ?_, y, hyS, hyT⟩
  obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
  obtain ⟨ℓ, hℓ, hℓj⟩ := mem_image.1 hi'
  have hne : j ≠ ℓ := fun h => disjoint_left.1 hR.1 hj (h ▸ hℓ)
  exact hC (ι j) j ℓ hne y (hyS j hj) (hℓj ▸ hyT ℓ hℓ)

/-- Colors `S`, `T` whose index images `ι(S)`, `ι(T)` are disjoint give a map `π` from the indices
back to the colors that is injective on `ι(S) ∪ ι(T)`, with `π i ∈ S` and `ι (π i) = i` for
`i ∈ ι(S)`, and `π i ∈ T` and `ι (π i) = i` for `i ∈ ι(T)`. -/
theorem exists_inv_of_disjoint_image {κ μ : Type*} [Nonempty κ] [DecidableEq μ] {S T : Finset κ}
    {ι : κ → μ}
    (hST : Disjoint (S.image ι) (T.image ι)) :
    ∃ π : μ → κ, Set.InjOn π ↑(S.image ι ∪ T.image ι) ∧
      (∀ i ∈ S.image ι, π i ∈ S ∧ ι (π i) = i) ∧ ∀ i ∈ T.image ι, π i ∈ T ∧ ι (π i) = i := by
  let π : μ → κ := fun i =>
    if h : ∃ j ∈ S ∪ T, ι j = i then h.choose else Classical.arbitrary κ
  have hπ : ∀ i ∈ (S ∪ T).image ι, π i ∈ S ∪ T ∧ ι (π i) = i := fun i hi => by
    have h : ∃ j ∈ S ∪ T, ι j = i := mem_image.1 hi
    simp only [π, h, dite_true]
    exact h.choose_spec
  have hπS : ∀ i ∈ S.image ι, π i ∈ S := fun i hi => by
    obtain ⟨h1, h2⟩ := hπ i ((image_union (f := ι) S T) ▸ mem_union_left _ hi)
    rcases mem_union.1 h1 with h | h
    · exact h
    · exact absurd (h2 ▸ mem_image_of_mem ι h) (disjoint_left.1 hST hi)
  have hπT : ∀ i ∈ T.image ι, π i ∈ T := fun i hi => by
    obtain ⟨h1, h2⟩ := hπ i ((image_union (f := ι) S T) ▸ mem_union_right _ hi)
    rcases mem_union.1 h1 with h | h
    · exact absurd (h2 ▸ mem_image_of_mem ι h) (disjoint_right.1 hST hi)
    · exact h
  refine ⟨π, fun i hi i' hi' h => ?_,
    fun i hi => ⟨hπS i hi, (hπ i ((image_union (f := ι) S T) ▸ mem_union_left _ hi)).2⟩,
    fun i hi => ⟨hπT i hi, (hπ i ((image_union (f := ι) S T) ▸ mem_union_right _ hi)).2⟩⟩
  rw [← image_union] at hi hi'
  rw [← (hπ i hi).2, ← (hπ i' hi').2, h]

/-- **Theorem 2.6** of arXiv:2509.07247, for one point set `X = X^{(j)}`. Let
`A_0^{(j)}, …, A_M^{(j)} ⊆ S^{e+1}` (`j ∈ [e + 2]`) be closed with
`A_i^{(j)} ∩ (−A_i^{(ℓ)}) = ∅` for `j ≠ ℓ`
and `⋃_i (A_i^{(j)} ∪ −A_i^{(j)}) = S^{e+1}`, and let `x_0, …, x_M ∈ ℝᵉ`. Then there are
disjoint `S, T ⊆ [M + 1]` and `π`, injective on `S ∪ T`, with
`conv{xᵢ | i ∈ S} ∩ conv{xᵢ | i ∈ T} ≠ ∅` and
`⋂_{i ∈ S} A_i^{(π i)} ∩ ⋂_{i ∈ T} (−A_i^{(π i)}) ≠ ∅`. -/
theorem theorem_2_6_eq (A : Fin (e + 2) → Fin (M + 1) → Set (Sphere (e + 1)))
    (hA : ∀ j i, IsClosed (A j i)) (hcov : ∀ j y, ∃ i, y ∈ A j i ∨ -y ∈ A j i)
    (hC : CrossDisjoint A)
    (x : Fin (M + 1) → Fin e → ℝ) :
    ∃ S T : Finset (Fin (M + 1)), Disjoint S T ∧
      (convexHull ℝ (x '' S) ∩ convexHull ℝ (x '' T)).Nonempty ∧
      ∃ π : Fin (M + 1) → Fin (e + 2), Set.InjOn π ↑(S ∪ T) ∧
        ∃ y, (∀ i ∈ S, y ∈ A (π i) i) ∧ ∀ i ∈ T, -y ∈ A (π i) i := by
  obtain ⟨S, T, ι, ⟨-, hmeet⟩, hST, y, hyS, hyT⟩ := theorem_2_6 A hA hcov hC fun _ => x
  obtain ⟨π, hπ, hπS, hπT⟩ := exists_inv_of_disjoint_image hST
  refine ⟨S.image ι, T.image ι, hST, ?_, π, hπ, y, fun i hi => ?_, fun i hi => ?_⟩
  · simpa only [coe_image, Set.image_image] using hmeet
  · have := hyS _ (hπS i hi).1
    rwa [(hπS i hi).2] at this
  · have := hyT _ (hπT i hi).1
    rwa [(hπT i hi).2] at this

/-- A family of points in `ℝᵉ` is *generic*: every Radon pair `(S, T)` (disjoint, with
`conv X_S ∩ conv X_T ≠ ∅`) involves at least `e + 2` of the points. -/
def IsGenericFamily {κ : Type*} (X : κ → Fin e → ℝ) : Prop :=
  ∀ S T : Finset κ, Disjoint S T → (convexHull ℝ (X '' S) ∩ convexHull ℝ (X '' T)).Nonempty →
    e + 2 ≤ #S + #T

/-- **Remark 2.7(2)** of arXiv:2509.07247. Without the condition `A_i^{(j)} ∩ (−A_i^{(ℓ)}) = ∅`,
if the union of the families `x^{(j)}` is generic, there is a partition `S ⊔ T = [e + 2]` and
indices `ι j` with `conv{x_{ι j}^{(j)} | j ∈ S} ∩ conv{x_{ι j}^{(j)} | j ∈ T} ≠ ∅` and
`⋂_{j ∈ S} A_{ι j}^{(j)} ∩ ⋂_{j ∈ T} (−A_{ι j}^{(j)}) ≠ ∅`. -/
theorem remark_2_7_2 (A : Fin (e + 2) → Fin (M + 1) → Set (Sphere (e + 1)))
    (hA : ∀ j i, IsClosed (A j i)) (hcov : ∀ j y, ∃ i, y ∈ A j i ∨ -y ∈ A j i)
    (x : Fin (e + 2) → Fin (M + 1) → Fin e → ℝ)
    (hgen : IsGenericFamily fun p : Fin (e + 2) × Fin (M + 1) => x p.1 p.2) :
    ∃ (S T : Finset (Fin (e + 2))) (ι : Fin (e + 2) → Fin (M + 1)), ColorfulRadon x S T ι ∧
      S ∪ T = univ ∧ ∃ y, (∀ j ∈ S, y ∈ A j (ι j)) ∧ ∀ j ∈ T, -y ∈ A j (ι j) := by
  obtain ⟨S, T, ι, hR, hy⟩ := colorful_pattern A hA hcov x
  refine ⟨S, T, ι, hR, ?_, hy⟩
  let g : Fin (e + 2) → Fin (e + 2) × Fin (M + 1) := fun j => (j, ι j)
  have hg : Function.Injective g := fun j j' h => congrArg Prod.fst h
  have himg : ∀ Q : Finset (Fin (e + 2)), (fun p : Fin (e + 2) × Fin (M + 1) => x p.1 p.2) ''
      ↑(Q.image g) = (fun j => x j (ι j)) '' ↑Q := fun Q => by
    rw [coe_image, Set.image_image]
  have hc := hgen (S.image g) (T.image g) ((disjoint_image hg).2 hR.1)
    (by rw [himg, himg]; exact hR.2)
  rw [card_image_of_injective _ hg, card_image_of_injective _ hg] at hc
  apply eq_univ_of_card
  rw [card_union_of_disjoint hR.1, Fintype.card_fin]
  have := card_le_univ (S ∪ T)
  rw [card_union_of_disjoint hR.1, Fintype.card_fin] at this
  omega

end FanCovering
