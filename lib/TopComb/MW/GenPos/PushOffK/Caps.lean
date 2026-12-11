module

public import TopComb.MW.GenPos.PushOffK.ConeEmbed
public import TopComb.MW.GenPos.PushOffK.WaterFill

@[expose] public section

/-!
# The caps

Let `Dom F W` be a full subcomplex of a complex `Xs F` in barycentric coordinates, and assume
that the link `Lk F σ` of every face `σ ⊆ W` is a PL `(m - #σ)`-sphere. We build a map `Ψ` on
`Dom F W` such that:
* `Ψ` sends the dual cell `dual σ` into the link of `σ` (`Ψ '' dual σ` is the **cap** of `σ`);
* `Ψ` is PL and injective on each dual cell;
* the open part of each cap avoids a given set `Ξ` of dimension `≤ w + 1`, the radial projection
  from `σ` of a given set `O` of dimension `≤ m - k - 3`, and, for every other face `σ'` treated
  earlier, the radial projection from `σ` of the join of `σ'` with its cap (`TopComb.MW.PushOffK.CapInv`).

The caps are built from the top dimension down (`TopComb.MW.PushOffK.exists_capInv`). The cap of `σ`
is a generic embedded cone, in a ball chart of the sphere `Lk F σ`, on the caps of the larger
faces (`TopComb.MW.PushOffK.exists_cone_embedding`). The dimension counts reduce to `k + w + 3 ≤ m`
and `2 k + 3 ≤ m`.
-/

noncomputable section

open Set Module TopComb Finset TauCeti

namespace TopComb.MW.PushOffK

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The link of `σ` in coordinates. -/
def Lk (F : Finset V → Prop) (σ : Finset V) : Set (V → ℝ) :=
  {c | c ∈ Xs F ∧ (∀ v ∈ σ, c v = 0) ∧ F (supp c ∪ σ)}

variable {F : Finset V → Prop} {W : Finset V}

theorem Lk_anti (hF : IsFaces F) {σ τ : Finset V} (h : σ ⊆ τ) : Lk F τ ⊆ Lk F σ := by
  rintro c ⟨hc, h0, hF'⟩
  refine ⟨hc, fun v hv => h0 v (h hv), hF _ _ hF' (Finset.union_subset_union le_rfl h) ?_⟩
  exact (supp_nonempty hc).mono Finset.subset_union_left

/-! ### Gluing PL maps -/

section Glue

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem isCompactPolyhedron_biUnion {ι : Type*} (s : Finset ι) {X : ι → Set E}
    (hX : ∀ i ∈ s, IsCompactPolyhedron (X i)) : IsCompactPolyhedron (⋃ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isCompactPolyhedron_iff_cells.2 ⟨∅, finite_empty, by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (hX a (mem_insert_self a s)).union (ih fun i hi => hX i (mem_insert_of_mem hi))

theorem isPLOn_biUnion {ι : Type*} (s : Finset ι) {X : ι → Set E}
    (hX : ∀ i ∈ s, IsCompactPolyhedron (X i)) {f : E → G} (hf : ∀ i ∈ s, TauCeti.IsPLOn f (X i)) :
    TauCeti.IsPLOn f (⋃ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isPLOn_iff.2 fun x hx => (Set.notMem_empty x hx).elim : TauCeti.IsPLOn f ∅)
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact isPLOn_union (hX a (mem_insert_self a s))
      (isCompactPolyhedron_biUnion s fun i hi => hX i (mem_insert_of_mem hi))
      (hf a (mem_insert_self a s)) (ih (fun i hi => hX i (mem_insert_of_mem hi))
        fun i hi => hf i (mem_insert_of_mem hi))

end Glue

/-! ### The invariant -/

/-- The faces of `F` inside `W`. -/
def facesJ (F : Finset V → Prop) (W : Finset V) : Finset (Finset V) :=
  (facesIn F W).filter fun σ => σ.Nonempty

theorem mem_facesJ {σ : Finset V} : σ ∈ facesJ F W ↔ F σ ∧ σ ⊆ W ∧ σ.Nonempty := by
  simp [facesJ, mem_facesIn, and_assoc]

/-- The set the cap of `σ` must avoid, given the earlier caps `P`. -/
def badSet (Ξ O : Set (V → ℝ)) (F : Finset V → Prop) (W : Finset V) (P : Finset (Finset V))
    (Ψ : (V → ℝ) → V → ℝ) (σ : Finset V) : Set (V → ℝ) :=
  Ξ ∪ radial σ O ∪ ⋃ σ' ∈ P, radial σ (joinFace σ' (Ψ '' dual F W σ'))

/-- **The cap invariant** for the set `P` of faces already treated. -/
structure CapInv (Ξ O : Set (V → ℝ)) (F : Finset V → Prop) (W : Finset V)
    (P : Finset (Finset V)) (Ψ : (V → ℝ) → V → ℝ) : Prop where
  sub : P ⊆ facesJ F W
  up : ∀ σ ∈ P, ∀ τ ∈ facesJ F W, σ ⊆ τ → τ ∈ P
  pl : ∀ σ ∈ P, TauCeti.IsPLOn Ψ (dual F W σ)
  inj : ∀ σ ∈ P, InjOn Ψ (dual F W σ)
  lk : ∀ σ ∈ P, MapsTo Ψ (dual F W σ) (Lk F σ)
  avoidΞ : ∀ σ ∈ P, ∀ z ∈ odual F W σ, Ψ z ∉ Ξ
  avoidO : ∀ σ ∈ P, ∀ z ∈ odual F W σ, Ψ z ∉ radial σ O
  gen : ∀ σ ∈ P, ∀ σ' ∈ P, σ ≠ σ' →
    (∀ z ∈ odual F W σ, Ψ z ∉ radial σ (joinFace σ' (Ψ '' dual F W σ'))) ∨
    (∀ z ∈ odual F W σ', Ψ z ∉ radial σ' (joinFace σ (Ψ '' dual F W σ)))

theorem capInv_empty (Ξ O : Set (V → ℝ)) (Ψ : (V → ℝ) → V → ℝ) : CapInv Ξ O F W ∅ Ψ where
  sub := empty_subset _
  up := by simp
  pl := by simp
  inj := by simp
  lk := by simp
  avoidΞ := by simp
  avoidO := by simp
  gen := by simp

/-- A cap point lies in the radial projection from its face of the join of any face with any
set containing it. -/
theorem mem_radial_joinFace_self {σ σ' : Finset V} (hσ' : σ'.Nonempty) {c : V → ℝ}
    (hc0 : ∀ v ∈ σ, c v = 0) (hc1 : ∑ x, c x = 1) {C : Set (V → ℝ)} (hcC : c ∈ C) :
    c ∈ radial σ (joinFace σ' C) := by
  refine ⟨hc0, hc1, 0, fun _ _ => rfl, 1, ⟨one_pos, le_rfl⟩, ?_⟩
  refine ⟨bary σ', ⟨fun x hx => bary_of_notMem hx, sum_bary hσ'⟩, c, hcC, 1,
    ⟨zero_le_one, le_rfl⟩, ?_⟩
  simp

section Inv

variable {Ξ O : Set (V → ℝ)} {P : Finset (Finset V)} {Ψ : (V → ℝ) → V → ℝ}

/-- The open caps of distinct treated faces are disjoint. -/
theorem CapInv.disjoint (h : CapInv Ξ O F W P Ψ) {σ σ' : Finset V} (hσ : σ ∈ P) (hσ' : σ' ∈ P)
    (hne : σ ≠ σ') {z z' : V → ℝ} (hz : z ∈ odual F W σ) (hz' : z' ∈ odual F W σ')
    (heq : Ψ z = Ψ z') : False := by
  have hc := h.lk σ hσ (odual_subset_dual hz)
  have hc' := h.lk σ' hσ' (odual_subset_dual hz')
  rcases h.gen σ hσ σ' hσ' hne with h1 | h1
  · exact h1 z hz (mem_radial_joinFace_self (mem_facesJ.1 (h.sub hσ')).2.2 hc.2.1 hc.1.2.1
      (heq ▸ ⟨z', odual_subset_dual hz', rfl⟩))
  · exact h1 z' hz' (mem_radial_joinFace_self (mem_facesJ.1 (h.sub hσ)).2.2 hc'.2.1 hc'.1.2.1
      (heq.symm ▸ ⟨z, odual_subset_dual hz, rfl⟩))

/-- `Ψ` is injective on the union of the treated dual cells. -/
theorem CapInv.injOn (h : CapInv Ξ O F W P Ψ) :
    InjOn Ψ {z | z ∈ Dom F W ∧ amax z ∈ P} := by
  rintro z ⟨hz, hzP⟩ z' ⟨hz', hz'P⟩ heq
  by_cases hτ : amax z = amax z'
  · exact h.inj _ hzP ⟨hz, le_rfl⟩ ⟨hz', hτ.le⟩ heq
  · exact (h.disjoint hzP hz'P hτ (mem_dual_amax hz) (mem_dual_amax hz') heq).elim

end Inv


/-! ### The data and the step -/

/-- The hypotheses of the cap construction. -/
structure CapData (Ξ O : Set (V → ℝ)) (F : Finset V → Prop) (W : Finset V) (m k w : ℕ) :
    Prop where
  faces : IsFaces F
  card : ∀ τ, F τ → τ ⊆ W → τ.card ≤ k + 1
  sphere : ∀ σ ∈ facesJ F W, IsPLSphere (m - σ.card) (Lk F σ)
  hm : 2 * k + 3 ≤ m
  hkw : k + w + 3 ≤ m
  dimΞ : DimLE Ξ ((w : ℤ) + 1)
  dimO : DimLE O ((m : ℤ) - k - 3)

section Step

variable {Ξ O : Set (V → ℝ)} {m k w : ℕ} {P : Finset (Finset V)} {Ψ : (V → ℝ) → V → ℝ}

theorem dimLE_image_dual (D : CapData Ξ O F W m k w) (h : CapInv Ξ O F W P Ψ) {σ : Finset V}
    (hσ : σ ∈ P) : DimLE (Ψ '' dual F W σ) ((k : ℤ) + 1 - σ.card) :=
  GenPosFam.dimLE_image_of_isPiecewiseAffineOn
    ((h.pl σ hσ).isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
      (isCompactPolyhedron_dual D.faces σ).isCompact) subset_rfl (dimLE_dual D.faces D.card σ)

theorem dimLE_badSet (D : CapData Ξ O F W m k w) (h : CapInv Ξ O F W P Ψ) (σ : Finset V) :
    DimLE (badSet Ξ O F W P Ψ σ) ((m : ℤ) - k - 2) := by
  have hm := D.hm
  have hkw := D.hkw
  refine ((D.dimΞ.mono subset_rfl (by omega)).union
    ((dimLE_radial σ D.dimO).mono subset_rfl (by omega))).union
    (DimLE.biUnion P.finite_toSet fun σ' hσ' => ?_)
  have hne := (mem_facesJ.1 (h.sub hσ')).2.2
  exact (dimLE_radial σ (dimLE_joinFace hne (dimLE_image_dual D h hσ'))).mono subset_rfl
    (by omega)

/-- **The step**: a new cap for a face all of whose proper cofaces are treated. -/
theorem CapInv.step (D : CapData Ξ O F W m k w) (h : CapInv Ξ O F W P Ψ) {σ : Finset V}
    (hσ : σ ∈ facesJ F W) (hσP : σ ∉ P) (hsup : ∀ τ ∈ facesJ F W, σ ⊂ τ → τ ∈ P) :
    ∃ Ψ', CapInv Ξ O F W (insert σ P) Ψ' := by
  classical
  obtain ⟨hσF, hσW, hσne⟩ := mem_facesJ.1 hσ
  have hF := D.faces
  set Z := bdual F W σ
  set Bad := badSet Ξ O F W P Ψ σ
  have hZP : ∀ z ∈ Z, amax z ∈ P := fun z hz =>
    hsup _ (mem_facesJ.2 (amax_face hF hz.1)) hz.2
  have hΨZpl : TauCeti.IsPLOn Ψ Z := by
    refine (isPLOn_biUnion P (fun τ _ => isCompactPolyhedron_dual hF τ) h.pl).mono
      fun z hz => ?_
    have hz' : z ∈ dual F W (amax z) := ⟨hz.1, le_rfl⟩
    exact Set.mem_iUnion₂.2 ⟨_, hZP z hz, hz'⟩
  have hΨZinj : InjOn Ψ Z := h.injOn.mono fun z hz =>
    (show z ∈ {z | z ∈ Dom F W ∧ amax z ∈ P} from ⟨hz.1, hZP z hz⟩)
  have hΨZS : MapsTo Ψ Z (Lk F σ) := fun z hz =>
    Lk_anti hF hz.2.le (h.lk _ (hZP z hz) ⟨hz.1, le_rfl⟩)
  have hBad := dimLE_badSet D h σ
  have hcard := D.card σ hσF hσW
  have hm := D.hm
  have hS := D.sphere σ hσ
  have hq : m - σ.card = (m - σ.card - 1) + 1 := by omega
  rw [hq] at hS
  -- the new cap
  obtain ⟨Φ, hΦpl, hΦinj, hΦeq, hΦS, hΦY⟩ : ∃ Φ : (V → ℝ) → V → ℝ,
      TauCeti.IsPLOn Φ (dual F W σ) ∧ InjOn Φ (dual F W σ) ∧ EqOn Φ Ψ Z ∧
      MapsTo Φ (dual F W σ) (Lk F σ) ∧ ∀ z ∈ odual F W σ, Φ z ∉ Bad := by
    by_cases hZne : Z.Nonempty
    · have hdual : dual F W σ = coneSet (bary σ) Z := by
        rw [dual_eq_cone hF hσF hσW hσne, Set.insert_eq_of_mem]
        obtain ⟨e, he⟩ := hZne
        exact ⟨e, he, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
      obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := exists_cone_embedding hS
        (isCompactPolyhedron_bdual hF σ) (bary_notMem_bdual hσne) (isConeInjective_bdual hσne)
        hΨZpl hΨZinj hΨZS (dimLE_bdual hF D.card σ) hBad (by omega)
        (by omega)
      refine ⟨Φ, hdual ▸ h1, hdual ▸ h2, h3, hdual ▸ h4, fun z hz => ?_⟩
      exact h5 z (hdual ▸ odual_subset_dual hz) (not_mem_bdual_of_mem_odual hz)
    · rw [Set.not_nonempty_iff_eq_empty] at hZne
      have hZ' : bdual F W σ = ∅ := hZne
      have hdual : dual F W σ = {bary σ} := by
        rw [dual_eq_cone hF hσF hσW hσne, hZ']
        ext z; simp [coneSet]
      obtain ⟨p, hpS, hpY⟩ := sphere_exists_notMem hS (hBad.mono subset_rfl (by omega))
      refine ⟨fun _ => p, hdual ▸ LinearFrame.Cap.isPLOn_const p _, ?_, fun z hz => ?_,
        fun _ _ => hpS, fun _ _ => hpY⟩
      · rw [hdual]; exact injOn_singleton _ _
      · rw [hZne] at hz; exact hz.elim
  -- the new map
  set Ψ' : (V → ℝ) → V → ℝ := fun z => if z ∈ odual F W σ then Φ z else Ψ z
  have hΨ'σ : EqOn Ψ' Φ (dual F W σ) := by
    intro z hz
    by_cases hzo : z ∈ odual F W σ
    · simp [Ψ', hzo]
    · have hzZ : z ∈ Z := by
        have hz' : z ∈ odual F W σ ∪ bdual F W σ := by rw [← dual_eq_odual_union_bdual]; exact hz
        rcases hz' with h' | h'
        · exact (hzo h').elim
        · exact h'
      simp only [Ψ', hzo, ↓reduceIte]
      exact (hΦeq hzZ).symm
  have hΨ'τ : ∀ τ ∈ P, EqOn Ψ' Ψ (dual F W τ) := by
    intro τ hτ z hz
    have hzo : z ∉ odual F W σ := fun hzo => by
      have : τ ⊆ σ := hzo.2 ▸ hz.2
      exact hσP (h.up τ hτ σ hσ this)
    simp [Ψ', hzo]
  have himg : ∀ τ ∈ P, Ψ' '' dual F W τ = Ψ '' dual F W τ := fun τ hτ =>
    Set.image_congr (hΨ'τ τ hτ)
  have hΦBad : ∀ z ∈ odual F W σ, Ψ' z ∉ Bad := fun z hz => by
    rw [hΨ'σ (odual_subset_dual hz)]; exact hΦY z hz
  have hbad1 : ∀ z ∈ odual F W σ, Ψ' z ∉ Ξ := fun z hz hΞ =>
    hΦBad z hz (Or.inl (Or.inl hΞ))
  have hbad2 : ∀ z ∈ odual F W σ, Ψ' z ∉ radial σ O := fun z hz hO =>
    hΦBad z hz (Or.inl (Or.inr hO))
  have hbad3 : ∀ σ' ∈ P, ∀ z ∈ odual F W σ,
      Ψ' z ∉ radial σ (joinFace σ' (Ψ' '' dual F W σ')) := fun σ' hσ' z hz hY => by
    rw [himg σ' hσ'] at hY
    exact hΦBad z hz (Or.inr (mem_biUnion hσ' hY))
  refine ⟨Ψ', ⟨insert_subset hσ h.sub, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro τ' hτ' τ hτ hττ
    rcases mem_insert.1 hτ' with rfl | hτ'
    · rcases hττ.eq_or_ssubset with rfl | hss
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (hsup τ hτ hss)
    · exact mem_insert_of_mem (h.up τ' hτ' τ hτ hττ)
  · intro τ hτ
    rcases mem_insert.1 hτ with rfl | hτ
    · exact hΦpl.congr hΨ'σ
    · exact (h.pl τ hτ).congr (hΨ'τ τ hτ)
  · intro τ hτ
    rcases mem_insert.1 hτ with rfl | hτ
    · exact hΦinj.congr hΨ'σ.symm
    · exact (h.inj τ hτ).congr (hΨ'τ τ hτ).symm
  · intro τ hτ
    rcases mem_insert.1 hτ with rfl | hτ
    · exact hΦS.congr hΨ'σ.symm
    · exact (h.lk τ hτ).congr (hΨ'τ τ hτ).symm
  · intro τ hτ z hz
    rcases mem_insert.1 hτ with rfl | hτ
    · exact hbad1 z hz
    · rw [hΨ'τ τ hτ (odual_subset_dual hz)]; exact h.avoidΞ τ hτ z hz
  · intro τ hτ z hz
    rcases mem_insert.1 hτ with rfl | hτ
    · exact hbad2 z hz
    · rw [hΨ'τ τ hτ (odual_subset_dual hz)]; exact h.avoidO τ hτ z hz
  · intro τ hτ τ' hτ' hne
    rcases mem_insert.1 hτ with rfl | hτP <;> rcases mem_insert.1 hτ' with rfl | hτ'P
    · exact (hne rfl).elim
    · exact .inl fun z hz => hbad3 τ' hτ'P z hz
    · exact .inr fun z hz => hbad3 τ hτP z hz
    · rw [himg τ hτP, himg τ' hτ'P]
      rcases h.gen τ hτP τ' hτ'P hne with h1 | h1
      · exact .inl fun z hz => by
          rw [hΨ'τ τ hτP (odual_subset_dual hz)]; exact h1 z hz
      · exact .inr fun z hz => by
          rw [hΨ'τ τ' hτ'P (odual_subset_dual hz)]; exact h1 z hz

/-- **The caps exist.** -/
theorem exists_capInv (D : CapData Ξ O F W m k w) :
    ∃ Ψ, CapInv Ξ O F W (facesJ F W) Ψ := by
  classical
  suffices key : ∀ n, ∀ P : Finset (Finset V), (facesJ F W \ P).card = n →
      (∃ Ψ, CapInv Ξ O F W P Ψ) → ∃ Ψ, CapInv Ξ O F W (facesJ F W) Ψ from
    key _ ∅ rfl ⟨0, capInv_empty Ξ O 0⟩
  intro n
  induction n with
  | zero =>
    rintro P hP ⟨Ψ, hΨ⟩
    have : P = facesJ F W := le_antisymm hΨ.sub (Finset.sdiff_eq_empty_iff_subset.1
      (Finset.card_eq_zero.1 hP))
    exact ⟨Ψ, this ▸ hΨ⟩
  | succ n ih =>
    rintro P hP ⟨Ψ, hΨ⟩
    have hne : (facesJ F W \ P).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨σ, hσ, hmax⟩ := Finset.exists_max_image _ Finset.card hne
    obtain ⟨hσJ, hσP⟩ := Finset.mem_sdiff.1 hσ
    have hsup : ∀ τ ∈ facesJ F W, σ ⊂ τ → τ ∈ P := fun τ hτ hστ => by
      by_contra hτP
      have := hmax τ (Finset.mem_sdiff.2 ⟨hτ, hτP⟩)
      exact absurd (Finset.card_lt_card hστ) (not_lt.2 this)
    obtain ⟨Ψ', hΨ'⟩ := hΨ.step D hσJ hσP hsup
    refine ih (insert σ P) ?_ ⟨Ψ', hΨ'⟩
    rw [Finset.sdiff_insert, Finset.card_erase_of_mem hσ, hP]
    rfl

end Step

end TopComb.MW.PushOffK
