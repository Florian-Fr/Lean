module

public import TauCeti.Topology.Homotopy.Extension.Ball
public import Mathlib.Topology.Piecewise
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

/-!
# Homotopies on a ball and its collar (the model of one cell)

The cell step of the globalization works in a model: a cell `σ^×` with its disk `N^×` becomes the
closed unit ball of a normed space with the closed ball of radius `½`. This file collects the
homotopy tools used there.

* `IsHtpy K S Y`: `(t, x) ↦ K t x` is continuous on `[0,1] × S` with values in `Y` (unbundled, so
  that sets in an ambient space can be used directly).
* `htpyConcat`: concatenation of homotopies, with its continuity (`IsHtpy.concat`).
* `exists_hep_closedBall`: the homotopy extension property of `(closedBall 0 R, sphere 0 R)` in a
  real normed space, with values in a prescribed set `Y`. It is TauCeti's
  `hasHomotopyExtensionProperty_sphere_closedBall`, unbundled.
* `exists_hep_annulus`: the homotopy extension property of the unit ball relative to the collar
  `{½ ≤ ‖x‖ ≤ 1}`, by closed pasting.
* `radialPush`: the radial deformation of the collar onto the unit sphere.
-/

namespace TopComb.MW

open Set Metric unitInterval Topology

section Htpy

variable {X α β : Type*} [TopologicalSpace X] [TopologicalSpace α] [TopologicalSpace β]

/-- `K` is a homotopy on `S` with values in `Y`: `(t, x) ↦ K t x` is continuous on `[0,1] × S`
and maps `S` into `Y` at every time `t ∈ [0,1]`. -/
structure IsHtpy (K : ℝ → X → α) (S : Set X) (Y : Set α) : Prop where
  cont : ContinuousOn (fun p : ℝ × X => K p.1 p.2) (Icc 0 1 ×ˢ S)
  mapsTo : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (K t) S Y

namespace IsHtpy

variable {K L : ℝ → X → α} {S T : Set X} {Y Y' : Set α}

theorem mono (h : IsHtpy K S Y) (hT : T ⊆ S) : IsHtpy K T Y :=
  ⟨h.cont.mono (prod_mono subset_rfl hT), fun t ht => (h.mapsTo t ht).mono_left hT⟩

theorem mono_right (h : IsHtpy K S Y) (hY : Y ⊆ Y') : IsHtpy K S Y' :=
  ⟨h.cont, fun t ht => (h.mapsTo t ht).mono_right hY⟩

/-- A time slice of a homotopy is continuous. -/
theorem continuousOn_slice (h : IsHtpy K S Y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (K t) S :=
  h.cont.comp (Continuous.prodMk continuous_const continuous_id).continuousOn
    fun _ hx => ⟨ht, hx⟩

/-- Homotopies that agree on `[0,1] × S`. -/
theorem congr (h : IsHtpy K S Y) (he : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, L t x = K t x) :
    IsHtpy L S Y :=
  ⟨h.cont.congr fun p hp => he p.1 hp.1 p.2 hp.2, fun t ht x hx => he t ht x hx ▸ h.mapsTo t ht hx⟩

/-- Pasting over two closed sets. -/
theorem union (h₁ : IsHtpy K S Y) (h₂ : IsHtpy K T Y) (hS : IsClosed S) (hT : IsClosed T) :
    IsHtpy K (S ∪ T) Y := by
  refine ⟨?_, fun t ht => (h₁.mapsTo t ht).union_union (h₂.mapsTo t ht) |>.mono_right
    (union_self Y).subset⟩
  rw [prod_union]
  exact h₁.cont.union_of_isClosed h₂.cont (isClosed_Icc.prod hS) (isClosed_Icc.prod hT)

/-- Precomposition with a map of spaces. -/
theorem comp_right {X' : Type*} [TopologicalSpace X'] (h : IsHtpy K S Y) {φ : X' → X}
    {S' : Set X'} (hφ : ContinuousOn φ S') (hm : MapsTo φ S' S) :
    IsHtpy (fun t x => K t (φ x)) S' Y := by
  refine ⟨?_, fun t ht x hx => h.mapsTo t ht (hm hx)⟩
  exact h.cont.comp (continuous_fst.continuousOn.prodMk (hφ.comp continuous_snd.continuousOn
    fun (_ : ℝ × X') (hp : _ ∈ Icc (0 : ℝ) 1 ×ˢ S') => hp.2))
    fun (_ : ℝ × X') (hp : _ ∈ Icc (0 : ℝ) 1 ×ˢ S') => ⟨hp.1, hm hp.2⟩

/-- Postcomposition with a map of targets. -/
theorem comp_left (h : IsHtpy K S Y) {ψ : α → β} {Z : Set β} (hψ : ContinuousOn ψ Y)
    (hm : MapsTo ψ Y Z) : IsHtpy (fun t x => ψ (K t x)) S Z :=
  ⟨hψ.comp h.cont fun p hp => h.mapsTo p.1 hp.1 hp.2, fun t ht _ hx => hm (h.mapsTo t ht hx)⟩

/-- Reparametrization of time. -/
theorem reparam (h : IsHtpy K S Y) {τ : ℝ → ℝ} (hτ : Continuous τ)
    (hm : MapsTo τ (Icc 0 1) (Icc 0 1)) : IsHtpy (fun t => K (τ t)) S Y := by
  refine ⟨?_, fun t ht => h.mapsTo _ (hm ht)⟩
  exact h.cont.comp ((hτ.comp continuous_fst).continuousOn.prodMk continuous_snd.continuousOn)
    fun p hp => ⟨hm hp.1, hp.2⟩

/-- Pasting over finitely many closed sets. -/
theorem iUnion {ι : Type*} [Finite ι] {T : ι → Set X} (h : ∀ i, IsHtpy K (T i) Y)
    (hT : ∀ i, IsClosed (T i)) : IsHtpy K (⋃ i, T i) Y := by
  refine ⟨?_, fun t ht x hx => ?_⟩
  · rw [prod_iUnion]
    exact (locallyFinite_of_finite _).continuousOn_iUnion
      (fun i => isClosed_Icc.prod (hT i)) fun i => (h i).cont
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact (h i).mapsTo t ht hi

end IsHtpy

omit [TopologicalSpace X] in
theorem mapsTo_prod_snd {s : Set ℝ} {t : Set X} : MapsTo Prod.snd (s ×ˢ t) t := fun _ hp => hp.2

/-- The constant homotopy of a map. -/
theorem isHtpy_const {φ : X → α} {S : Set X} {Y : Set α} (hφ : ContinuousOn φ S)
    (hY : MapsTo φ S Y) : IsHtpy (fun _ => φ) S Y :=
  ⟨hφ.comp continuous_snd.continuousOn fun _ hp => hp.2, fun _ _ => hY⟩

/-- Concatenation of homotopies: `K₁` on `[0, ½]`, then `K₂` on `[½, 1]`. -/
noncomputable def htpyConcat (K₁ K₂ : ℝ → X → α) : ℝ → X → α :=
  fun t x => if t ≤ 1 / 2 then K₁ (2 * t) x else K₂ (2 * t - 1) x

omit [TopologicalSpace X] [TopologicalSpace α] in
@[simp] theorem htpyConcat_zero (K₁ K₂ : ℝ → X → α) : htpyConcat K₁ K₂ 0 = K₁ 0 := by
  funext x; simp [htpyConcat]

omit [TopologicalSpace X] [TopologicalSpace α] in
@[simp] theorem htpyConcat_one (K₁ K₂ : ℝ → X → α) : htpyConcat K₁ K₂ 1 = K₂ 1 := by
  funext x; norm_num [htpyConcat]

omit [TopologicalSpace X] [TopologicalSpace α] in
/-- Concatenations of homotopies that agree on `S` agree on `S`. -/
theorem htpyConcat_eq {K₁ K₂ L₁ L₂ : ℝ → X → α} {S : Set X}
    (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, K₁ t x = L₁ t x)
    (h₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, K₂ t x = L₂ t x) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, htpyConcat K₁ K₂ t x = htpyConcat L₁ L₂ t x := by
  intro t ht x hx
  unfold htpyConcat
  split_ifs with h
  · exact h₁ _ ⟨by linarith [ht.1], by linarith⟩ x hx
  · exact h₂ _ ⟨by linarith, by linarith [ht.2]⟩ x hx

theorem IsHtpy.concat {K₁ K₂ : ℝ → X → α} {S : Set X} {Y : Set α} (h₁ : IsHtpy K₁ S Y)
    (h₂ : IsHtpy K₂ S Y) (h₁₂ : ∀ x ∈ S, K₁ 1 x = K₂ 0 x) (hS : IsClosed S) :
    IsHtpy (htpyConcat K₁ K₂) S Y := by
  refine ⟨?_, fun t ht x hx => ?_⟩
  · have hsplit : Icc (0 : ℝ) 1 ×ˢ S = (Icc 0 (1 / 2) ×ˢ S) ∪ (Icc (1 / 2) 1 ×ˢ S) := by
      rw [← union_prod, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    rw [hsplit]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod hS) (isClosed_Icc.prod hS)
    · refine (h₁.cont.comp (f := fun p : ℝ × X => (2 * p.1, p.2)) (by fun_prop)
        fun (p : ℝ × X) (hp : p ∈ Icc (0 : ℝ) (1 / 2) ×ˢ S) =>
          ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩).congr
        fun (p : ℝ × X) (hp : p ∈ Icc (0 : ℝ) (1 / 2) ×ˢ S) => ?_
      show htpyConcat K₁ K₂ p.1 p.2 = K₁ (2 * p.1) p.2
      have h12 : p.1 ≤ 1 / 2 := hp.1.2
      simp only [htpyConcat, h12, ↓reduceIte]
    · refine (h₂.cont.comp (f := fun p : ℝ × X => (2 * p.1 - 1, p.2)) (by fun_prop)
        fun (p : ℝ × X) (hp : p ∈ Icc (1 / 2 : ℝ) 1 ×ˢ S) =>
          ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩).congr
        fun (p : ℝ × X) (hp : p ∈ Icc (1 / 2 : ℝ) 1 ×ˢ S) => ?_
      show htpyConcat K₁ K₂ p.1 p.2 = K₂ (2 * p.1 - 1) p.2
      simp only [htpyConcat]
      split_ifs with h
      · have : p.1 = 1 / 2 := le_antisymm h hp.1.1
        rw [this]; norm_num; exact h₁₂ _ hp.2
      · rfl
  · unfold htpyConcat
    split_ifs with h
    · exact h₁.mapsTo _ ⟨by linarith [ht.1], by linarith⟩ hx
    · exact h₂.mapsTo _ ⟨by linarith, by linarith [ht.2]⟩ hx

end Htpy

section Ball

variable {E α : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace α]

/-- The homotopy extension property of the closed unit ball relative to the unit sphere, with
values in a set `Y` (TauCeti's `hasHomotopyExtensionProperty_sphere_closedBall`, unbundled). -/
theorem exists_hep_closedBall_one {Y : Set α} {φ : E → α}
    (hφ : ContinuousOn φ (closedBall 0 1)) (hφY : MapsTo φ (closedBall 0 1) Y)
    {K : ℝ → E → α} (hK : IsHtpy K (sphere 0 1) Y) (h0 : ∀ x ∈ sphere (0 : E) 1, K 0 x = φ x) :
    ∃ G : ℝ → E → α, IsHtpy G (closedBall 0 1) Y ∧ (∀ x ∈ closedBall (0 : E) 1, G 0 x = φ x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere (0 : E) 1, G t x = K t x := by
  set B : Set E := closedBall 0 1
  set A : Set B := Subtype.val ⁻¹' sphere (0 : E) 1
  have hep := TauCeti.hasHomotopyExtensionProperty_sphere_closedBall (E := E)
  let f : C(B, Y) := ⟨fun x => ⟨φ x, hφY x.2⟩, (hφ.domRestrict).subtype_mk _⟩
  have hHc : Continuous fun p : I × A => K p.1 p.2.1.1 := by
    have : Continuous fun p : I × A => ((p.1 : ℝ), p.2.1.1) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    exact hK.cont.comp_continuous this fun p => ⟨p.1.2, p.2.2⟩
  let H : C(I × A, Y) :=
    ⟨fun p => ⟨K p.1 p.2.1.1, hK.mapsTo p.1 p.1.2 p.2.2⟩, hHc.subtype_mk _⟩
  obtain ⟨G, hG0, hGA⟩ := (TauCeti.hasHomotopyExtensionProperty_iff.1 hep) f H
    fun a => Subtype.ext (h0 _ a.2)
  classical
  let G' : ℝ → E → α := fun t x =>
    if hx : x ∈ B then (G (Set.projIcc 0 1 zero_le_one t, ⟨x, hx⟩) : α) else φ x
  refine ⟨G', ⟨?_, fun t _ x hx => ?_⟩, fun x hx => ?_, fun t ht x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Icc (0 : ℝ) 1 ×ˢ B).domRestrict (fun p : ℝ × E => G' p.1 p.2) =
        fun p => (G (Set.projIcc 0 1 zero_le_one p.1.1, ⟨p.1.2, p.2.2⟩) : α) := by
      funext p
      have hp : p.1.2 ∈ B := p.2.2
      show G' p.1.1 p.1.2 = _
      simp only [G', hp, ↓reduceDIte]
    rw [heq]
    refine continuous_subtype_val.comp (G.continuous.comp ?_)
    exact (continuous_projIcc.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  · simp only [G', hx, ↓reduceDIte]
    exact (G _).2
  · simp only [G', hx, ↓reduceDIte]
    have := hG0 ⟨x, hx⟩
    rw [show Set.projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : I) from Set.projIcc_left _]
    exact congrArg Subtype.val this
  · have hxB : x ∈ B := sphere_subset_closedBall hx
    simp only [G', hxB, ↓reduceDIte]
    have := hGA (Set.projIcc 0 1 zero_le_one t) ⟨⟨x, hxB⟩, hx⟩
    rw [this]
    simp [H, Set.projIcc_of_mem _ ht]

theorem mem_closedBall_smul_iff {R : ℝ} (hR : 0 < R) {x : E} :
    R • x ∈ closedBall (0 : E) R ↔ x ∈ closedBall (0 : E) 1 := by
  simp only [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hR.le]
  constructor
  · intro h; nlinarith [norm_nonneg x]
  · intro h; nlinarith [norm_nonneg x]

theorem mem_sphere_smul_iff {R : ℝ} (hR : 0 < R) {x : E} :
    R • x ∈ sphere (0 : E) R ↔ x ∈ sphere (0 : E) 1 := by
  simp only [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hR.le]
  constructor
  · intro h
    have : R * (‖x‖ - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h' <;> [linarith; linarith]
  · intro h; rw [h, mul_one]

/-- The homotopy extension property of `(closedBall 0 R, sphere 0 R)`, `R > 0`, with values in
a set `Y`. -/
theorem exists_hep_closedBall {R : ℝ} (hR : 0 < R) {Y : Set α} {φ : E → α}
    (hφ : ContinuousOn φ (closedBall 0 R)) (hφY : MapsTo φ (closedBall 0 R) Y)
    {K : ℝ → E → α} (hK : IsHtpy K (sphere 0 R) Y) (h0 : ∀ x ∈ sphere (0 : E) R, K 0 x = φ x) :
    ∃ G : ℝ → E → α, IsHtpy G (closedBall 0 R) Y ∧ (∀ x ∈ closedBall (0 : E) R, G 0 x = φ x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere (0 : E) R, G t x = K t x := by
  have hsc : Continuous fun x : E => R • x := continuous_const.smul continuous_id
  have hsc' : Continuous fun x : E => R⁻¹ • x := continuous_const.smul continuous_id
  have hR' : R ≠ 0 := hR.ne'
  obtain ⟨G, hG, hG0, hGS⟩ := exists_hep_closedBall_one (E := E) (Y := Y)
    (φ := fun x => φ (R • x)) (hφ.comp hsc.continuousOn fun x hx => (mem_closedBall_smul_iff hR).2 hx)
    (fun x hx => hφY ((mem_closedBall_smul_iff hR).2 hx))
    (K := fun t x => K t (R • x)) (hK.comp_right hsc.continuousOn
      fun x hx => (mem_sphere_smul_iff hR).2 hx) (fun x hx => h0 _ ((mem_sphere_smul_iff hR).2 hx))
  have back : ∀ x : E, R • (R⁻¹ • x) = x := fun x => by rw [smul_smul, mul_inv_cancel₀ hR', one_smul]
  refine ⟨fun t x => G t (R⁻¹ • x), hG.comp_right hsc'.continuousOn fun x hx => ?_,
    fun x hx => ?_, fun t ht x hx => ?_⟩
  · exact (mem_closedBall_smul_iff hR).1 ((back x).symm ▸ hx)
  · simp only [hG0 _ ((mem_closedBall_smul_iff hR).1 ((back x).symm ▸ hx)), back]
  · simp only [hGS t ht _ ((mem_sphere_smul_iff hR).1 ((back x).symm ▸ hx)), back]

/-- The collar `{½ ≤ ‖x‖ ≤ 1}` of the unit sphere. -/
def collar (E : Type) [NormedAddCommGroup E] : Set E := {x | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1}

omit [NormedSpace ℝ E] [TopologicalSpace α] in
theorem isClosed_collar : IsClosed (collar E) :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

omit [NormedSpace ℝ E] [TopologicalSpace α] in
theorem closedBall_eq_union_collar :
    closedBall (0 : E) 1 = closedBall 0 (1 / 2) ∪ collar E := by
  ext x
  simp only [mem_closedBall_zero_iff, collar, mem_union, Set.mem_ofPred_eq]
  constructor
  · intro h; by_cases h' : ‖x‖ ≤ 1 / 2
    · exact Or.inl h'
    · exact Or.inr ⟨by linarith, h⟩
  · rintro (h | h)
    · linarith
    · exact h.2

omit [NormedSpace ℝ E] [TopologicalSpace α] in
theorem sphere_subset_collar : sphere (0 : E) 1 ⊆ collar E := fun x hx => by
  rw [mem_sphere_zero_iff_norm] at hx; exact ⟨by rw [hx]; norm_num, hx.le⟩

omit [NormedSpace ℝ E] [TopologicalSpace α] in
theorem sphere_half_subset_collar : sphere (0 : E) (1 / 2) ⊆ collar E := fun x hx => by
  rw [mem_sphere_zero_iff_norm] at hx; exact ⟨hx.ge, by rw [hx]; norm_num⟩

omit [NormedSpace ℝ E] [TopologicalSpace α] in
theorem collar_subset_closedBall : collar E ⊆ closedBall 0 1 := fun _ hx =>
  mem_closedBall_zero_iff.2 hx.2

/-- The homotopy extension property of the unit ball relative to the collar, with values in `Y`:
closed pasting of the ball of radius `½` and the collar. -/
theorem exists_hep_collar {Y : Set α} {φ : E → α}
    (hφ : ContinuousOn φ (closedBall 0 1)) (hφY : MapsTo φ (closedBall 0 1) Y)
    {K : ℝ → E → α} (hK : IsHtpy K (collar E) Y) (h0 : ∀ x ∈ collar E, K 0 x = φ x) :
    ∃ G : ℝ → E → α, IsHtpy G (closedBall 0 1) Y ∧ (∀ x ∈ closedBall (0 : E) 1, G 0 x = φ x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ collar E, G t x = K t x := by
  have hsub : closedBall (0 : E) (1 / 2) ⊆ closedBall 0 1 := closedBall_subset_closedBall (by norm_num)
  obtain ⟨G₀, hG₀, hG₀0, hG₀S⟩ := exists_hep_closedBall (E := E) (R := 1 / 2) (by norm_num)
    (hφ.mono hsub) (hφY.mono_left hsub) (hK.mono sphere_half_subset_collar)
    fun x hx => h0 x (sphere_half_subset_collar hx)
  classical
  let G : ℝ → E → α := fun t x => if ‖x‖ ≤ 1 / 2 then G₀ t x else K t x
  have hGin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : E) (1 / 2), G t x = G₀ t x :=
    fun t _ x hx => by simp only [G, mem_closedBall_zero_iff.1 hx, ↓reduceIte]
  have hGout : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ collar E, G t x = K t x := by
    intro t ht x hx
    simp only [G]
    split_ifs with h
    · exact hG₀S t ht x (mem_sphere_zero_iff_norm.2 (le_antisymm h hx.1))
    · rfl
  refine ⟨G, ?_, fun x hx => ?_, hGout⟩
  · rw [closedBall_eq_union_collar]
    exact (hG₀.congr hGin).union (hK.congr hGout) isClosed_closedBall isClosed_collar
  · rw [closedBall_eq_union_collar] at hx
    rcases hx with hx | hx
    · rw [hGin 0 ⟨le_rfl, zero_le_one⟩ x hx, hG₀0 x hx]
    · rw [hGout 0 ⟨le_rfl, zero_le_one⟩ x hx, h0 x hx]

/-- The radial deformation of the collar onto the unit sphere:
`x ↦ (1 - τ) x + τ x / ‖x‖`. -/
noncomputable def radialPush (τ : ℝ) (x : E) : E := ((1 - τ) + τ * ‖x‖⁻¹) • x

theorem norm_radialPush {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {x : E} (hx : x ≠ 0) :
    ‖radialPush τ x‖ = (1 - τ) * ‖x‖ + τ := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hc : 0 ≤ (1 - τ) + τ * ‖x‖⁻¹ := by
    have := hτ.1; have := hτ.2; positivity
  rw [radialPush, norm_smul, Real.norm_of_nonneg hc, add_mul, mul_assoc, inv_mul_cancel₀ hn.ne',
    mul_one]

theorem radialPush_mem_collar {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {x : E} (hx : x ∈ collar E) :
    radialPush τ x ∈ collar E := by
  have hx0 : x ≠ 0 := fun h => by have := hx.1; rw [h, norm_zero] at this; norm_num at this
  have := hx.1; have := hx.2; have := hτ.1; have := hτ.2
  refine ⟨?_, ?_⟩ <;> rw [norm_radialPush hτ hx0] <;> nlinarith

theorem radialPush_zero (x : E) : radialPush 0 x = x := by simp [radialPush]

theorem radialPush_one_mem_sphere {x : E} (hx : x ≠ 0) : radialPush 1 x ∈ sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_radialPush ⟨zero_le_one, le_rfl⟩ hx]; ring

theorem radialPush_of_mem_sphere (τ : ℝ) {x : E} (hx : x ∈ sphere (0 : E) 1) :
    radialPush τ x = x := by
  rw [mem_sphere_zero_iff_norm] at hx; simp [radialPush, hx]

theorem continuousOn_radialPush :
    ContinuousOn (fun p : ℝ × E => radialPush p.1 p.2) (univ ×ˢ collar E) := by
  refine ContinuousOn.smul ?_ continuous_snd.continuousOn
  refine (continuous_const.sub continuous_fst).continuousOn.add
    (continuous_fst.continuousOn.mul (ContinuousOn.inv₀ (continuous_norm.comp continuous_snd).continuousOn
      fun p hp => ?_))
  have := hp.2.1
  intro h; rw [h] at this; norm_num at this

end Ball

end TopComb.MW
