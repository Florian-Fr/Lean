module

public import TopComb.TransformationGroups.PlumbingChainMap

/-!
# The boundary of the plumbing is `Σ_{k+1}^{2n-1}`

Theorem V.8.1 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 271: the `O(n)`-space `∂P^{2n}(A_k)` is equivalent to the `O(n)`-space `Σ_{k+1}^{2n-1}` of
Section I.7 (`TopComb.nonempty_equivariantHomeomorph_plumbingBoundary_sigmaSpace`).

In the book the theorem follows from the classification theorem V.6.4 and the computation of
`H₁(∂P⁴(A_k))` from the intersection matrix. The proof here compares the gluing maps, for every `n`.
The tangent sphere bundle of `Sⁿ` is glued from two copies of `S^{n-1} × Dⁿ` by the clutching
function `(x, y) ↦ (x, -θ_x(y))`, and the plumbing interchanges the factors of `S^{n-1} × S^{n-1}`;
so `∂P^{2n}(A_k)` is glued from two copies of `S^{n-1} × Dⁿ` by a word in these two maps, which is
`φ^{k+1}` up to a map that extends over `S^{n-1} × Dⁿ`. The map is described in
`TopComb.TransformationGroups.PlumbingChainMap`; here it is shown to be bijective.
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix

namespace TopComb

/-- A function on a subset of `I × Y`, `I` discrete, is continuous if it is continuous on the slices
`{i} × Y`. -/
theorem continuous_subtype_prod_of_discrete {I Y Z : Type*} [TopologicalSpace I]
    [DiscreteTopology I] [TopologicalSpace Y] [TopologicalSpace Z] {P : Set (I × Y)} {f : P → Z}
    (h : ∀ i, Continuous fun y : {y : Y | (i, y) ∈ P} => f ⟨(i, y.1), y.2⟩) : Continuous f := by
  refine continuous_def.2 fun U hU => isOpen_iff_forall_mem_open.2 ?_
  rintro ⟨⟨i, y⟩, hp⟩ hy
  obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.1 (hU.preimage (h i))
  refine ⟨{q | q.1.1 = i ∧ q.1.2 ∈ V}, ?_, ?_, rfl, ?_⟩
  · rintro ⟨⟨j, z⟩, hq⟩ ⟨rfl, hz⟩
    exact (Set.ext_iff.1 hVU ⟨z, hq⟩).1 hz
  · exact ((isOpen_discrete {i}).preimage (continuous_fst.comp continuous_subtype_val)).inter
      (hV.preimage (continuous_snd.comp continuous_subtype_val))
  · exact (Set.ext_iff.1 hVU ⟨y, hp⟩).2 hy

variable {n k : ℕ}

namespace PlumbingBoundary

open Plumbing

theorem mem_rightSet {p : PlumbingPieces n k} (hp : p ∈ boundaryPieces n k)
    (h : ¬((p.1 : ℕ) = 0 ∧ 0 ≤ p.2.height)) : p.2 ∈ rightSet n p.1 :=
  ⟨hp.1, hp.2.1, hp.2.2, fun h₀ => (not_le.1 fun h' => h ⟨h₀, h'⟩).le⟩

/-- **The map to `Σ_{k+1}^{2n-1}`** on the pieces of the boundary of the plumbing. -/
def pieceMap (e₁ e₂ : ℤˣ) (p : boundaryPieces n k) : SigmaSpace n ((k + 1 : ℕ) : ℤ) :=
  if h : (p.1.1 : ℕ) = 0 ∧ 0 ≤ p.1.2.height then .inl (leftMap e₁ e₂ p.1.2 p.2.1 h.2)
  else .inr (rightMap p.1.1 ⟨p.1.2, mem_rightSet p.2 h⟩)

variable {e₁ e₂ : ℤˣ}

theorem pieceMap_of_left (p : boundaryPieces n k) (h₀ : (p.1.1 : ℕ) = 0) (h : 0 ≤ p.1.2.height) :
    pieceMap e₁ e₂ p = .inl (leftMap e₁ e₂ p.1.2 p.2.1 h) := by
  unfold pieceMap
  exact dite_eq_left ⟨h₀, h⟩

/-- The signs `ε₁`, `ε₂` of `TopComb.exists_signs_sigmaPhi_pow`. -/
def IsSigns (n k : ℕ) (e₁ e₂ : ℤˣ) : Prop :=
  ∀ a : SigmaTorus n, (sigmaPhi n ^ (k + 1)) (SigmaTorus.sign e₁ e₂ a.theta) =
    (plumbingPhi n ^ k) a.swap

theorem pieceMap_of_right (hs : IsSigns n k e₁ e₂) (p : boundaryPieces n k)
    (hp : p.1.2 ∈ rightSet n p.1.1) :
    pieceMap e₁ e₂ p = .inr (rightMap p.1.1 ⟨p.1.2, hp⟩) := by
  by_cases h : (p.1.1 : ℕ) = 0 ∧ 0 ≤ p.1.2.height
  · rw [pieceMap_of_left p h.1 h.2]
    obtain ⟨⟨⟨i, hi⟩, e⟩, hp'⟩ := p
    obtain rfl : i = 0 := h.1
    exact inl_leftMap_eq_inr_rightMap hi hs ⟨e, hp⟩ (le_antisymm (hp.2.2.2 rfl) h.2)
  · unfold pieceMap
    exact dite_eq_right h

theorem continuous_pieceMap (hs : IsSigns n k e₁ e₂) :
    Continuous (pieceMap (n := n) (k := k) e₁ e₂) := by
  refine continuous_subtype_prod_of_discrete fun i => ?_
  let g : {e : TangentDisk n | (i, e) ∈ boundaryPieces n k} → SigmaSpace n ((k + 1 : ℕ) : ℤ) :=
    fun e => pieceMap e₁ e₂ ⟨(i, e.1), e.2⟩
  have hh : Continuous fun e : {e : TangentDisk n | (i, e) ∈ boundaryPieces n k} => e.1.height :=
    TangentDisk.continuous_height.comp continuous_subtype_val
  -- the part that is mapped to the second copy
  have hr (S : Set {e : TangentDisk n | (i, e) ∈ boundaryPieces n k})
      (hS : ∀ e ∈ S, e.1 ∈ rightSet n i) : ContinuousOn g S := by
    have h₁ : Continuous fun e : S => (⟨e.1.1, hS e.1 e.2⟩ : rightSet n i) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    exact (SigmaSpace.continuous_inr.comp ((continuous_rightMap i).comp h₁)).congr fun e =>
      (pieceMap_of_right hs ⟨(i, e.1.1), e.1.2⟩ (hS e.1 e.2)).symm
  change Continuous g
  rw [← continuousOn_univ]
  by_cases hi : (i : ℕ) = 0
  · have h₂ : ContinuousOn g {e | 0 ≤ e.1.height} := by
      have h₁ : Continuous fun e : {e : {e : TangentDisk n | (i, e) ∈ boundaryPieces n k} |
          0 ≤ e.1.height} =>
            (⟨e.1.1, e.1.2.1, e.2⟩ : {e : TangentDisk n | e.IsUnit ∧ 0 ≤ e.height}) :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      refine continuousOn_iff_continuous_domRestrict.2 ?_
      exact (SigmaSpace.continuous_inl.comp ((continuous_leftMap e₁ e₂).comp h₁)).congr fun e =>
        (pieceMap_of_left ⟨(i, e.1.1), e.1.2⟩ hi e.2).symm
    have h₃ : ContinuousOn g {e | e.1.height ≤ 0} :=
      hr _ fun e he => ⟨e.2.1, e.2.2.1, e.2.2.2, fun _ => he⟩
    refine (h₂.union_of_isClosed h₃ (isClosed_le continuous_const hh)
      (isClosed_le hh continuous_const)).mono fun e _ => ?_
    exact le_total 0 e.1.height
  · exact hr univ fun e _ => ⟨e.2.1, e.2.2.1, e.2.2.2, fun h => (hi h).elim⟩

theorem pieceMap_smul (hs : IsSigns n k e₁ e₂) (A : orthogonalGroup (Fin n) ℝ)
    (p : boundaryPieces n k) (hp : (p.1.1, A • p.1.2) ∈ boundaryPieces n k) :
    pieceMap e₁ e₂ ⟨(p.1.1, A • p.1.2), hp⟩ = A • pieceMap e₁ e₂ p := by
  by_cases h : (p.1.1 : ℕ) = 0 ∧ 0 ≤ p.1.2.height
  · have h₂ := pieceMap_of_left (e₁ := e₁) (e₂ := e₂) ⟨(p.1.1, A • p.1.2), hp⟩ h.1 h.2
    rw [pieceMap_of_left p h.1 h.2, SigmaSpace.smul_inl]
    exact h₂.trans (congrArg SigmaSpace.inl (leftMap_smul e₁ e₂ A p.2.1 h.2))
  · have h₁ := mem_rightSet p.2 h
    have h₂ := pieceMap_of_right hs ⟨(p.1.1, A • p.1.2), hp⟩ (smul_mem_rightSet A h₁)
    rw [pieceMap_of_right hs p h₁, SigmaSpace.smul_inr]
    exact h₂.trans (congrArg SigmaSpace.inr (rightMap_smul A ⟨p.1.2, h₁⟩))

/-! ### Injectivity -/

theorem PlumbingGlue.mem_rightSet {p q : PlumbingPieces n k} (h : PlumbingGlue p q)
    (hp : p.2.IsUnit) (hq : q.2.IsUnit) : p.2 ∈ rightSet n p.1 ∧ q.2 ∈ rightSet n q.1 := by
  have h₁ := (isUnit_iff_of_plumbingGlue h).1.1 hp
  have h₂ := (isUnit_iff_of_plumbingGlue h).2.1 hq
  have h₃ := h.1
  refine ⟨⟨hp, fun _ => h₂, fun _ => ?_, fun _ => ?_⟩, hq, fun _ => ?_, fun _ => h₁, fun h' => ?_⟩
  · linarith [h.height_fst]
  · linarith [h.height_fst]
  · linarith [h.height_snd]
  · omega

/-- **The map respects the plumbing.** -/
theorem pieceMap_eq_of_mk_eq (hs : IsSigns n k e₁ e₂) {p q : boundaryPieces n k}
    (h : PlumbingBoundary.mk p = PlumbingBoundary.mk q) : pieceMap e₁ e₂ p = pieceMap e₁ e₂ q := by
  have key {p q : boundaryPieces n k} (h : PlumbingGlue p.1 q.1) :
      pieceMap e₁ e₂ p = pieceMap e₁ e₂ q := by
    have h' := PlumbingGlue.mem_rightSet h p.2.1 q.2.1
    rw [pieceMap_of_right hs p h'.1, pieceMap_of_right hs q h'.2]
    exact congrArg SigmaSpace.inr (rightMap_eq_of_plumbingGlue h h'.1 h'.2)
  rcases PlumbingBoundary.mk_eq_iff.1 h with rfl | h | h
  · rfl
  · exact key h
  · exact (key h).symm

section Injective

variable {i j : Fin k}

theorem level_eq_of_rightMap_eq {e : rightSet n i} {e' : rightSet n j}
    (h : rightMap i e = rightMap j e') : level i e.1 = level j e'.1 := by
  have h₁ : radius i e.1 = radius j e'.1 := by
    rw [← norm_rightMap_snd, ← norm_rightMap_snd, h]
  have h₂ := congrArg (· ^ 2) h₁
  simp only [radius_sq] at h₂
  exact (div_left_inj₀ (levelMax_pos i).ne').1 h₂

theorem ext_reflect {e e' : TangentDisk n} (h : e.height ≠ 1) (h₁ : e.height = e'.height)
    (h₂ : e.base = e'.base) (h₃ : e.reflect.coord = e'.reflect.coord) : e = e' := by
  rw [← e.reflect_reflect, ← e'.reflect_reflect]
  refine congrArg TangentDisk.reflect (TangentDisk.ext_coord ?_ ?_ h₂ h₃)
  · rw [TangentDisk.height_reflect]
    exact fun h' => h (neg_injective h')
  · rw [TangentDisk.height_reflect, TangentDisk.height_reflect, h₁]

/-- The second part of the map is injective on every copy. -/
theorem rightMap_injective (i : Fin k) : Function.Injective (rightMap (n := n) i) := by
  intro e e' h
  have h₁ : e.1.height = e'.1.height := by
    have := level_eq_of_rightMap_eq h
    unfold level at this
    linarith
  have hh := height_le e.2
  have h₂ : e.1.height ≠ 1 := by linarith
  refine Subtype.ext ?_
  by_cases hx : e.1.base = 0
  · have hx' : e'.1.base = 0 := by
      by_contra h'
      exact (TangentDisk.base_ne_zero_iff.2 (h₁ ▸ TangentDisk.base_ne_zero_iff.1 h')) hx
    have hi : ¬(i : ℕ) + 1 < k := fun hi => base_ne_zero e.2 hi hx
    refine ext_reflect h₂ h₁ (hx.trans hx'.symm) ?_
    rw [rightMap_eq_mk e hi, rightMap_eq_mk e' hi] at h
    exact congrArg SigmaPiece.fst h
  · have hb := TangentDisk.base_ne_zero_iff.1 hx
    have hx' : e'.1.base ≠ 0 := TangentDisk.base_ne_zero_iff.2 (h₁ ▸ hb)
    have hr : radius i e.1 = radius i e'.1 := by
      rw [radius, radius, level_eq_of_rightMap_eq h]
    have hr₀ : radius i e.1 ≠ 0 := by
      refine (Real.sqrt_pos.2 (div_pos ?_ (levelMax_pos i))).ne'
      have h' : ((i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast i.2
      unfold level
      linarith
    rw [rightMap_eq_scale e hx, rightMap_eq_scale e' hx'] at h
    have h₃ : (plumbingPhi n ^ (k - 1 - i)) (e.1.torusPoint e.2.1 hx) =
        (plumbingPhi n ^ (k - 1 - i)) (e'.1.torusPoint e'.2.1 hx') := by
      have h₅ := congrArg SigmaPiece.fst h
      refine SigmaTorus.ext h₅ (smul_right_injective _ hr₀ ?_)
      have h₄ := congrArg SigmaPiece.snd h
      rw [SigmaTorus.scale_snd, SigmaTorus.scale_snd, ← hr] at h₄
      exact h₄
    have h₄ := (plumbingPhi n ^ (k - 1 - (i : ℕ)) : SigmaTorus n ≃ₜ SigmaTorus n).injective h₃
    refine ext_reflect h₂ h₁ ?_ (congrArg SigmaTorus.fst h₄)
    have h₅ : ‖e.1.base‖⁻¹ • e.1.base = ‖e'.1.base‖⁻¹ • e'.1.base := congrArg SigmaTorus.snd h₄
    have h₆ : ‖e.1.base‖ = ‖e'.1.base‖ := by
      have h₇ := e.1.height_sq_add
      rw [h₁, ← e'.1.height_sq_add, add_right_inj] at h₇
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h₇
    rw [← h₆] at h₅
    exact smul_right_injective _ (inv_ne_zero (norm_ne_zero_iff.2 hx)) h₅

/-- Points of different copies with the same image are identified by the plumbing. -/
theorem plumbingGlue_of_rightMap_eq (hij : i < j) {e : rightSet n i} {e' : rightSet n j}
    (h : rightMap i e = rightMap j e') : PlumbingGlue (i, e.1) (j, e'.1) := by
  have hij' : (i : ℕ) < j := hij
  have hi : (i : ℕ) + 1 < k := lt_of_le_of_lt hij j.2
  have h₁ := level_eq_of_rightMap_eq h
  have h₂ := height_le e'.2
  have h₃ := e.2.2.1 hi
  unfold level at h₁
  have h₄ : (j : ℕ) = i + 1 := by
    by_contra h'
    have h₅ : ((i : ℕ) : ℝ) + 2 ≤ (j : ℕ) := by
      exact_mod_cast (show (i : ℕ) + 2 ≤ j by omega)
    linarith
  have h₅ : ((j : ℕ) : ℝ) = (i : ℕ) + 1 := by exact_mod_cast h₄
  rw [h₅] at h₁
  obtain ⟨q, hq⟩ := exists_plumbingGlue_right (p := (i, e.1)) hi (by
    change e.1.height ≤ _; linarith)
  have hqu : q.2.IsUnit := (isUnit_iff_of_plumbingGlue hq).2.2 h₃
  have hq' := (PlumbingGlue.mem_rightSet hq e.2.1 hqu).2
  obtain ⟨j', e''⟩ := q
  obtain rfl : j' = j := Fin.ext (hq.1.symm.trans h₄.symm)
  have h₆ : (⟨e'', hq'⟩ : rightSet n j') = e' := rightMap_injective j'
    ((rightMap_eq_of_plumbingGlue hq e.2 hq').symm.trans h)
  rw [← h₆]
  exact hq

end Injective

/-- **The map is injective** on the boundary of the plumbing. -/
theorem mk_eq_of_pieceMap_eq (hs : IsSigns n k e₁ e₂) {p q : boundaryPieces n k}
    (h : pieceMap e₁ e₂ p = pieceMap e₁ e₂ q) :
    PlumbingBoundary.mk p = PlumbingBoundary.mk q := by
  -- the points over the open hemisphere `a > 0` of the copy `0`
  have hl {p : boundaryPieces n k} (h₀ : (p.1.1 : ℕ) = 0) (h₁ : 0 < p.1.2.height) :
      leftMap e₁ e₂ p.1.2 p.2.1 h₁.le ∉ sigmaTorus n := by
    change ¬‖(leftMap e₁ e₂ p.1.2 p.2.1 h₁.le).snd‖ = 1
    rw [norm_leftMap_snd]
    have := p.1.2.height_sq_add
    intro h'
    rw [h'] at this
    nlinarith
  have hr {p : boundaryPieces n k} (h₀ : ¬((p.1.1 : ℕ) = 0 ∧ 0 < p.1.2.height)) :
      p.1.2 ∈ rightSet n p.1.1 :=
    ⟨p.2.1, p.2.2.1, p.2.2.2, fun h' => not_lt.1 fun h'' => h₀ ⟨h', h''⟩⟩
  refine PlumbingBoundary.mk_eq_iff.2 ?_
  by_cases hp : (p.1.1 : ℕ) = 0 ∧ 0 < p.1.2.height
  · rw [pieceMap_of_left p hp.1 hp.2.le] at h
    by_cases hq : (q.1.1 : ℕ) = 0 ∧ 0 < q.1.2.height
    · rw [pieceMap_of_left q hq.1 hq.2.le, SigmaSpace.inl_eq_inl_iff (hl hp.1 hp.2)] at h
      exact .inl (Subtype.ext (Prod.ext (Fin.ext (hp.1.trans hq.1.symm)) (leftMap_injective h)))
    · rw [pieceMap_of_right hs q (hr hq)] at h
      exact (SigmaSpace.inl_ne_inr (hl hp.1 hp.2) _ h).elim
  · rw [pieceMap_of_right hs p (hr hp)] at h
    by_cases hq : (q.1.1 : ℕ) = 0 ∧ 0 < q.1.2.height
    · rw [pieceMap_of_left q hq.1 hq.2.le] at h
      exact (SigmaSpace.inl_ne_inr (hl hq.1 hq.2) _ h.symm).elim
    · rw [pieceMap_of_right hs q (hr hq)] at h
      have h₁ := SigmaSpace.inr_injective h
      have hp' := hr hp
      have hq' := hr hq
      obtain ⟨⟨i, e⟩, he⟩ := p
      obtain ⟨⟨j, e'⟩, he'⟩ := q
      rcases lt_trichotomy i j with hij | hij | hij
      · exact .inr (.inl (plumbingGlue_of_rightMap_eq hij h₁))
      · subst hij
        have h₂ := congrArg Subtype.val (rightMap_injective i h₁)
        exact .inl (Subtype.ext (Prod.ext rfl h₂))
      · exact .inr (.inr (plumbingGlue_of_rightMap_eq hij h₁.symm))

/-! ### Surjectivity -/

theorem exists_leftMap_eq (e₁ e₂ : ℤˣ) (q : SigmaPiece n) :
    ∃ (e : TangentDisk n) (hu : e.IsUnit) (h : 0 ≤ e.height), leftMap e₁ e₂ e hu h = q := by
  let q' := SigmaPiece.signTheta e₁ e₂ q
  have h₁ : 0 ≤ 1 - ‖q'.snd‖ ^ 2 := sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) q'.norm_snd_le)
  have h₂ := Real.sqrt_nonneg (1 - ‖q'.snd‖ ^ 2)
  let e : TangentDisk n := TangentDisk.ofCoord (√(1 - ‖q'.snd‖ ^ 2)) q'.snd q'.fst
    (by rw [Real.sq_sqrt h₁, sub_add_cancel]) (by linarith) q'.norm_fst.le
  have h₃ : e.height ≠ -1 := by
    change √(1 - ‖q'.snd‖ ^ 2) ≠ -1
    linarith
  have hc : e.coord = q'.fst := TangentDisk.coord_ofCoord ..
  have hb : e.base = q'.snd := rfl
  refine ⟨e, (TangentDisk.isUnit_iff_norm_coord h₃).2 (hc ▸ q'.norm_fst), h₂, ?_⟩
  refine Eq.trans ?_ (SigmaPiece.signTheta_signTheta e₁ e₂ q)
  exact congrArg (SigmaPiece.signTheta e₁ e₂) (SigmaPiece.ext
    ((SigmaPiece.mk_fst ..).trans hc) ((SigmaPiece.mk_snd ..).trans hb))

/-- The copy and the height of the point of the plumbing over a given radius. -/
theorem exists_level_eq (hk : 0 < k) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ∃ (i : Fin k) (a : ℝ), 8 / 5 * ((k : ℝ) - 1 - (i : ℕ)) + 1 + a = levelMax k * r ^ 2 ∧
      -1 ≤ a ∧ a ≤ 4 / 5 ∧ ((i : ℕ) + 1 < k → -(4 / 5) ≤ a) ∧ ((i : ℕ) = 0 → a ≤ 0) := by
  set N := levelMax k * r ^ 2 with hN
  have hD : 0 < levelMax k := levelMax_pos (⟨0, hk⟩ : Fin k)
  have h₁ : 0 ≤ N := mul_nonneg hD.le (sq_nonneg r)
  have h₂ : N ≤ levelMax k := mul_le_of_le_one_right hD.le (pow_le_one₀ hr hr')
  have hk₁ : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  set m := ⌈(N - 9 / 5) / (8 / 5)⌉₊ with hm
  have h₃ : (N - 9 / 5) / (8 / 5) ≤ m := Nat.le_ceil _
  have h₄ : m ≤ k - 1 := by
    refine Nat.ceil_le.2 ?_
    rw [hk₁, div_le_iff₀ (by norm_num)]
    unfold levelMax at h₂
    linarith
  rw [div_le_iff₀ (by norm_num)] at h₃
  have h₅ : 0 < m → -(4 / 5) < N - 1 - 8 / 5 * m := fun h => by
    have h₆ : ((m - 1 : ℕ) : ℝ) < (N - 9 / 5) / (8 / 5) := Nat.lt_ceil.1 (Nat.sub_lt h one_pos)
    rw [Nat.cast_sub h, Nat.cast_one, lt_div_iff₀ (by norm_num)] at h₆
    linarith
  have hi : ((k - 1 - m : ℕ) : ℝ) = k - 1 - m := by rw [Nat.cast_sub h₄, hk₁]
  refine ⟨⟨k - 1 - m, by omega⟩, N - 1 - 8 / 5 * m, ?_, ?_, by linarith, fun h => ?_, fun h => ?_⟩
  · change 8 / 5 * ((k : ℝ) - 1 - ((k - 1 - m : ℕ) : ℝ)) + 1 + _ = _
    rw [hi]
    ring
  · rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, Nat.cast_zero]
      linarith
    · linarith [h₅ h]
  · refine (h₅ ?_).le
    have h' : k - 1 - m + 1 < k := h
    omega
  · have h' : k - 1 - m = 0 := h
    have h₆ : (m : ℝ) = k - 1 := by
      rw [← hk₁]
      exact_mod_cast (by omega : m = k - 1)
    rw [h₆]
    unfold levelMax at h₂
    linarith

theorem exists_rightMap_eq (hk : 0 < k) (q : SigmaPiece n) :
    ∃ (i : Fin k) (e : rightSet n i), rightMap i e = q := by
  obtain ⟨i, a, ha, ha₁, ha₂, ha₃, ha₄⟩ := exists_level_eq hk (norm_nonneg q.snd) q.norm_snd_le
  have hD := levelMax_pos i
  have hik : ((i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast i.2
  -- a unit vector at height `a` with given transport to `-x₀`
  have key (x y : EuclideanSpace ℝ (Fin n)) (hx : a ^ 2 + ‖x‖ ^ 2 = 1) (hy : ‖y‖ = 1) :
      ∃ e : rightSet n i, e.1.height = a ∧ e.1.base = x ∧ e.1.reflect.coord = y := by
    let e₀ : TangentDisk n := TangentDisk.ofCoord (-a) x y (by rwa [neg_sq])
      (by linarith) hy.le
    have hc : e₀.coord = y := TangentDisk.coord_ofCoord ..
    have hh : e₀.height = -a := rfl
    have hu : e₀.reflect.IsUnit := TangentDisk.isUnit_reflect_iff.2
      ((TangentDisk.isUnit_iff_norm_coord (by rw [hh]; linarith)).2 (hc ▸ hy))
    have hr : e₀.reflect.height = a := neg_neg a
    refine ⟨⟨e₀.reflect, hu, ?_, ?_, ?_⟩, hr, rfl, ?_⟩
    · exact fun h => by rw [hr]; exact ha₃ h
    · exact fun _ => by rw [hr]; exact ha₂
    · exact fun h => by rw [hr]; exact ha₄ h
    · rw [TangentDisk.reflect_reflect, hc]
  rcases eq_or_lt_of_le ha₁ with h | h
  · -- the pole `-x₀` of the last copy
    have hi : ¬(i : ℕ) + 1 < k := fun h' => by linarith [ha₃ h']
    have hk' : (k : ℝ) = (i : ℕ) + 1 := by exact_mod_cast (le_antisymm i.2 (not_lt.1 hi)).symm
    have hq : q.snd = 0 := by
      have h₁ : levelMax k * ‖q.snd‖ ^ 2 = 0 := by
        rw [← ha, ← h, hk']
        ring
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
        ((mul_eq_zero.1 h₁).resolve_left hD.ne'))
    obtain ⟨e, -, he, hc⟩ := key 0 q.fst (by rw [← h, norm_zero]; norm_num) q.norm_fst
    refine ⟨i, e, ?_⟩
    rw [rightMap_eq_mk e hi]
    refine SigmaPiece.ext hc ?_
    rw [SigmaPiece.mk_snd, he, smul_zero, hq]
  · have hq : 0 < ‖q.snd‖ := by
      refine lt_of_le_of_ne (norm_nonneg _) fun h' => ?_
      rw [← h', zero_pow two_ne_zero, mul_zero] at ha
      linarith
    let t₀ : SigmaTorus n := SigmaTorus.mk q.fst (‖q.snd‖⁻¹ • q.snd) q.norm_fst
      (norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.1 hq))
    let Ψ : SigmaTorus n ≃ₜ SigmaTorus n := plumbingPhi n ^ (k - 1 - (i : ℕ))
    let t := Ψ.symm t₀
    have hc₀ : 0 < 1 - a ^ 2 := by nlinarith
    have hc : 0 < √(1 - a ^ 2) := Real.sqrt_pos.2 hc₀
    have hx : ‖√(1 - a ^ 2) • t.snd‖ = √(1 - a ^ 2) := by
      rw [norm_smul, t.norm_snd, mul_one, Real.norm_of_nonneg hc.le]
    obtain ⟨e, hh, hb, hy⟩ := key (√(1 - a ^ 2) • t.snd) t.fst
      (by rw [hx, Real.sq_sqrt hc₀.le]; ring) t.norm_fst
    have hb₀ : e.1.base ≠ 0 := by
      rw [← norm_pos_iff, hb, hx]
      exact hc
    have ht : e.1.torusPoint e.2.1 hb₀ = t := by
      refine SigmaTorus.ext hy ?_
      change ‖e.1.base‖⁻¹ • e.1.base = t.snd
      rw [hb, hx, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    have hr : radius i e.1 = ‖q.snd‖ := by
      rw [radius, level, hh, ha, mul_div_cancel_left₀ _ hD.ne', Real.sqrt_sq hq.le]
    refine ⟨i, e, ?_⟩
    have h₁ : (plumbingPhi n ^ (k - 1 - (i : ℕ))) t = t₀ := Ψ.apply_symm_apply t₀
    rw [rightMap_eq_scale e hb₀, ht, h₁]
    refine SigmaPiece.ext rfl ?_
    rw [SigmaTorus.scale_snd, hr]
    change ‖q.snd‖ • ‖q.snd‖⁻¹ • q.snd = q.snd
    rw [smul_smul, mul_inv_cancel₀ hq.ne', one_smul]

/-- **The map is surjective.** -/
theorem surjective_pieceMap (hk : 0 < k) (hs : IsSigns n k e₁ e₂) :
    Function.Surjective (pieceMap (n := n) (k := k) e₁ e₂) := by
  intro z
  rcases SigmaSpace.inl_or_inr z with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · obtain ⟨e, hu, h, hq⟩ := exists_leftMap_eq e₁ e₂ q
    refine ⟨⟨((⟨0, hk⟩ : Fin k), e), hu, fun _ => ?_, fun h' => absurd h' (lt_irrefl 0)⟩, ?_⟩
    · change -(4 / 5) ≤ e.height
      linarith
    · rw [pieceMap_of_left _ rfl h]
      exact congrArg SigmaSpace.inl hq
  · obtain ⟨i, e, hq⟩ := exists_rightMap_eq hk q
    refine ⟨⟨(i, e.1), e.2.1, e.2.2.1, e.2.2.2.1⟩, ?_⟩
    rw [pieceMap_of_right hs _ e.2]
    exact congrArg SigmaSpace.inr hq

end PlumbingBoundary

open PlumbingBoundary in
/-- **Theorem V.8.1** (Bredon, *Introduction to Compact Transformation Groups*, p. 271): for `k ≥ 1`
the `O(n)`-space `∂P^{2n}(A_k)` is equivalent to the `O(n)`-space `Σ_{k+1}^{2n-1}`. -/
theorem nonempty_equivariantHomeomorph_plumbingBoundary_sigmaSpace (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (PlumbingBoundary n k)
      (SigmaSpace n ((k + 1 : ℕ) : ℤ))) := by
  obtain ⟨e₁, e₂, hs⟩ := exists_signs_sigmaPhi_pow n k
  have hs : IsSigns n k e₁ e₂ := hs
  let f : C(Plumbing.boundaryPieces n k, SigmaSpace n ((k + 1 : ℕ) : ℤ)) :=
    ⟨pieceMap e₁ e₂, continuous_pieceMap hs⟩
  have hq : Topology.IsQuotientMap
      (⟨PlumbingBoundary.mk, PlumbingBoundary.continuous_mk⟩ :
        C(Plumbing.boundaryPieces n k, PlumbingBoundary n k)) := PlumbingBoundary.isQuotientMap_mk
  have hf (p q : Plumbing.boundaryPieces n k)
      (h : PlumbingBoundary.mk p = PlumbingBoundary.mk q) : f p = f q :=
    pieceMap_eq_of_mk_eq hs h
  let F : C(PlumbingBoundary n k, SigmaSpace n ((k + 1 : ℕ) : ℤ)) := hq.lift f hf
  have hF (p) : F (PlumbingBoundary.mk p) = pieceMap e₁ e₂ p :=
    DFunLike.congr_fun (hq.lift_comp f hf) p
  have hb : Function.Bijective F := by
    constructor
    · intro z w h
      obtain ⟨p, rfl⟩ := PlumbingBoundary.surjective_mk z
      obtain ⟨q, rfl⟩ := PlumbingBoundary.surjective_mk w
      rw [hF, hF] at h
      exact mk_eq_of_pieceMap_eq hs h
    · intro z
      obtain ⟨p, rfl⟩ := surjective_pieceMap hk hs z
      exact ⟨_, hF p⟩
  refine ⟨{ F.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hb) with
    map_smul' := fun A z => ?_ }⟩
  change F (A • z) = A • F z
  obtain ⟨p, rfl⟩ := PlumbingBoundary.surjective_mk z
  have hp : (p.1.1, A • p.1.2) ∈ Plumbing.boundaryPieces n k :=
    ⟨(TangentDisk.isUnit_smul_iff A _).2 p.2.1, p.2.2⟩
  have h : A • PlumbingBoundary.mk p = PlumbingBoundary.mk ⟨(p.1.1, A • p.1.2), hp⟩ := rfl
  rw [h, hF, hF]
  exact pieceMap_smul hs A p hp

end TopComb
