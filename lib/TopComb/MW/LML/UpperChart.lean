module

public import TopComb.MW.LML.UpperRecognition
public import TauCeti.Topology.PL.Germ

@[expose] public section

/-!
# Global coordinates for a local boundary chart

A PL coordinate map between neighborhoods in vector spaces has a conical germ.
The forward and inverse germs extend to mutually inverse PL maps on the whole
ambient spaces. Consequently an elementary collapse located in such a chart can
be tested in flat coordinates, including its arbitrary compact fixed part.
-/

noncomputable section

open Set Filter Topology TauCeti

namespace TopComb.MW.LinearFrame.LML

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem homogeneous_left_inv {x : E} {y : F} {f : E → F} {g : F → E}
    {L : E → F} {K : F → E} (hL : ∀ t : ℝ, 0 ≤ t → ∀ v, L (t • v) = t • L v)
    (hK : ∀ t : ℝ, 0 ≤ t → ∀ v, K (t • v) = t • K v)
    (hf : ∀ᶠ u in 𝓝 x, f u = y + L (u-x)) (hg : ∀ᶠ w in 𝓝 y, g w = x + K (w-y))
    (hi : ∀ᶠ u in 𝓝 x, g (f u) = u) : Function.LeftInverse K L := by
  intro v
  have hx : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
    have h : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hy : Tendsto (fun t : ℝ => y + t • L v) (𝓝[>] 0) (𝓝 y) := by
    have h : Continuous (fun t : ℝ => y + t • L v) := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  obtain ⟨t,⟨h1,h2⟩,h3,ht⟩ := ((hx.eventually (hf.and hi)).and
    ((hy.eventually hg).and (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin))).exists
  rw [add_sub_cancel_left,hL t ht.le] at h1
  rw [h1,h3,add_sub_cancel_left,hK t ht.le] at h2
  exact smul_right_injective E ht.ne' (add_left_cancel h2)

private theorem isPLOn_translation (x : E) : TauCeti.IsPLOn (fun v : E => x + v) univ :=
  isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ E x + ContinuousAffineMap.id ℝ E) univ

private theorem isPLOn_sub_point (x : E) : TauCeti.IsPLOn (fun v : E => v - x) univ :=
  isPLOn_continuousAffineMap (ContinuousAffineMap.id ℝ E - ContinuousAffineMap.const ℝ E x) univ

/-- The germ of a PL homeomorphism at an ambient interior point extends to a global
PL homeomorphism, provided the corresponding target point is also interior. -/
theorem exists_ambient_pl_chart {B : Set E} {B' : Set F} (e : PLEquiv B B')
    (p : B) (hp : (p : E) ∈ interior B) (hq : (e.toHomeomorph p : F) ∈ interior B') :
    ∃ H : E ≃ₜ F, TauCeti.IsPLOn H univ ∧ TauCeti.IsPLOn H.symm univ ∧
      ∀ᶠ x in 𝓝 (p : E), ∀ hx : x ∈ B, H x = (e.toHomeomorph ⟨x,hx⟩ : F) := by
  let q := e.toHomeomorph p
  obtain ⟨f,g,hf,hg,hfe,hge⟩ := e.exists_maps
  have hf0 : f p = (q : F) := hfe p
  have hg0 : g q = (p : E) := (hge q).trans (congrArg Subtype.val (e.toHomeomorph.symm_apply_apply p))
  have hB := mem_interior_iff_mem_nhds.1 hp
  have hB' := mem_interior_iff_mem_nhds.1 hq
  obtain ⟨L,hL,hLhom,hLf⟩ := (hf.isPLWithinAt p.2).exists_eventually_eq_add_homogeneous hB
  obtain ⟨K,hK,hKhom,hKg⟩ := (hg.isPLWithinAt q.2).exists_eventually_eq_add_homogeneous hB'
  rw [hf0] at hLf
  rw [hg0] at hKg
  have hl : Function.LeftInverse K L := homogeneous_left_inv hLhom hKhom hLf hKg (by
    filter_upwards [hB] with x hx
    rw [hfe ⟨x,hx⟩,hge (e.toHomeomorph ⟨x,hx⟩),Homeomorph.symm_apply_apply])
  have hr : Function.LeftInverse L K := homogeneous_left_inv hKhom hLhom hKg hLf (by
    filter_upwards [hB'] with y hy
    rw [hge ⟨y,hy⟩,hfe (e.toHomeomorph.symm ⟨y,hy⟩),Homeomorph.apply_symm_apply])
  let forward := fun x : E => (q : F) + L (x-p)
  let backward := fun y : F => (p : E) + K (y-q)
  have hforward : TauCeti.IsPLOn forward univ := (isPLOn_translation (q:F)).comp
    (hL.isPLOn.comp (isPLOn_sub_point (p:E)) (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have hbackward : TauCeti.IsPLOn backward univ := (isPLOn_translation (p:E)).comp
    (hK.isPLOn.comp (isPLOn_sub_point (q:F)) (mapsTo_univ _ _)) (mapsTo_univ _ _)
  let H : E ≃ₜ F :=
    { toFun := forward
      invFun := backward
      left_inv := fun x => by simp [forward,backward,hl _]
      right_inv := fun y => by simp [forward,backward,hr _]
      continuous_toFun := continuousOn_univ.1 hforward.continuousOn
      continuous_invFun := continuousOn_univ.1 hbackward.continuousOn }
  refine ⟨H,hforward,hbackward,?_⟩
  filter_upwards [hLf] with x hx hxB
  exact hx.symm.trans (hfe ⟨x,hxB⟩)

/-- Restrict a global PL coordinate change to any set. -/
def ambient_chart_restrict (H : E ≃ₜ F) (hf : TauCeti.IsPLOn H univ) (hg : TauCeti.IsPLOn H.symm univ)
    (X : Set E) : PLEquiv X (H '' X) :=
  PLEquiv.ofInverse H H.symm (hf.mono (subset_univ _)) (hg.mono (subset_univ _))
    (mapsTo_image _ _) (by rintro _ ⟨x,hx,rfl⟩; simpa using hx)
    (fun _ _ => H.symm_apply_apply _) (fun _ _ => H.apply_symm_apply _)

/-- Expansion invariance is unchanged by a global PL coordinate change. -/
theorem expansionInv_of_ambient_image (H : E ≃ₜ F) (hf : TauCeti.IsPLOn H univ) (hg : TauCeti.IsPLOn H.symm univ)
    {M X Y V : Set E} (h : ExpansionInv (H '' M) (H '' X) (H '' Y) (H '' V)) :
    ExpansionInv M X Y V := by
  have hmem {S : Set E} {v : F} : v ∈ H '' S ↔ H.symm v ∈ S := by
    constructor
    · rintro ⟨u,hu,rfl⟩; simpa using hu
    · intro hv; exact ⟨_,hv,H.apply_symm_apply _⟩
  have pull {Z : Set E} {f : E → ℝ} (hψ : IsNbhdFn M Z f) : IsNbhdFn (H '' M) (H '' Z) (f ∘ H.symm) :=
    ⟨hψ.1.comp (hg.mono (subset_univ _)) (fun _ hv => hmem.1 hv),
      fun _ hv => hψ.2.1 _ (hmem.1 hv), fun v hv => (hψ.2.2 _ (hmem.1 hv)).trans hmem.symm⟩
  let change {f : E → ℝ} (ε : ℝ) :
      PLEquiv {u ∈ M | f u ≤ ε} {v ∈ H '' M | (f ∘ H.symm) v ≤ ε} :=
    PLEquiv.ofInverse H H.symm (hf.mono (subset_univ _)) (hg.mono (subset_univ _))
      (fun u hu => ⟨mem_image_of_mem H hu.1,by simpa using hu.2⟩)
      (fun _ hv => ⟨hmem.1 hv.1,hv.2⟩)
      (fun _ _ => H.symm_apply_apply _) (fun _ _ => H.apply_symm_apply _)
  intro ψ ψ' hψ hψ'
  filter_upwards [h _ _ (pull hψ) (pull hψ')] with ε ⟨e,he⟩
  refine ⟨((change (f:=ψ) ε).trans e).trans (change (f:=ψ') ε).symm, fun u => ?_⟩
  change H.symm (e.toHomeomorph ((change (f:=ψ) ε).toHomeomorph u)) ∈ V ↔ (u:E) ∈ V
  rw [← hmem,he]
  change H (u:E) ∈ H '' V ↔ (u:E) ∈ V
  rw [hmem,H.symm_apply_apply]

end TopComb.MW.LinearFrame.LML
