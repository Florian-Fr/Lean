module

public import TopComb.Unknot.SignedCutBase
public import TopComb.Unknot.ConeTrick
public import TopComb.Unknot.Model
public import TopComb.PLMfd.Absorb
public import TopComb.PLTop.Codim
public import TauCeti.Analysis.Convex.SimplicialComplex.Cone
public import TauCeti.Analysis.Convex.SimplicialComplex.Glue
public import TauCeti.Analysis.Convex.SimplicialComplex.Map
public import TauCeti.Analysis.Convex.SimplicialComplex.Interpolation

@[expose] public section

/-!
# Lemma 1 for balls from Lemma 1 for spheres

`signedCutBallStmt_of_sphere : (∀ m, SignedCutSphereStmt m) → SignedCutBallStmt`. For a
triangulated PL `m`-ball `M ⊆ ℝˢ` whose boundary `L = ∂M` is a subcomplex, attach the cone on `L`
from the apex `e = (0, 1) ∈ ℝˢ⁺¹` and give the apex the value `-1`. The union
`M' = M × 0 ∪ e * (L × 0)` is a PL `m`-sphere (two standard balls glued along their common
boundary, `IsStdBallPair.isStdSpherePair_union`), triangulated by `T × 0` and the cone on
`J × 0` (`SignedCutBall.sphereCx`). The cone `C × 0` and `A × 0` stay full, and the signed function
of the sphere is negative off `M × 0`, because the vertices of `L` in `C` lie in `A`. So
`{h' ≥ 0} = {h ≥ 0} × 0`, and the sphere case applies. The assertion `{h ≥ 0} ∩ ∂M = C ∩ ∂M` is
`IsSignedFn.inter_nonneg` for `Y = ∂M`.
-/

noncomputable section

open Set Finset Geometry

namespace TopComb

namespace SignedCutBall

variable {s : ℕ}

/-- The inclusion `ℝˢ → ℝˢ⁺¹`, `x ↦ (x, 0)`. -/
abbrev incl (s : ℕ) : (Fin s → ℝ) →L[ℝ] (Fin (s + 1) → ℝ) := zeroExt (Nat.le_succ s)

/-- The projection `ℝˢ⁺¹ → ℝˢ`. -/
abbrev proj (s : ℕ) : (Fin (s + 1) → ℝ) →L[ℝ] (Fin s → ℝ) := restrictFirst (Nat.le_succ s)

/-- The apex `(0, 1)`. -/
def apex (s : ℕ) : Fin (s + 1) → ℝ := Pi.single (Fin.last s) 1

theorem incl_last (x : Fin s → ℝ) : incl s x (Fin.last s) = 0 := by
  simp [zeroExt_apply]

theorem apex_last : apex s (Fin.last s) = 1 := by simp [apex]

theorem proj_incl (x : Fin s → ℝ) : proj s (incl s x) = x := restrictFirst_zeroExt _ x

theorem incl_injective : Function.Injective (incl s) := fun x y hxy => by
  rw [← proj_incl x, ← proj_incl y, hxy]

theorem incl_proj {y : Fin (s + 1) → ℝ} (hy : y (Fin.last s) = 0) : incl s (proj s y) = y :=
  zeroExt_restrictFirst _ fun i hi => by
    have : i = Fin.last s := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
    rw [this]
    exact hy

theorem apex_notMem_image (X : Set (Fin s → ℝ)) : apex s ∉ incl s '' X := by
  rintro ⟨x, -, hx⟩
  have := congrFun hx (Fin.last s)
  rw [incl_last, apex_last] at this
  exact zero_ne_one this

/-- The apex sees `X × 0` injectively. -/
theorem isConeInjective_apex (X : Set (Fin s → ℝ)) : IsConeInjective (apex s) (incl s '' X) := by
  rintro _ ⟨y, -, rfl⟩ _ ⟨y', -, rfl⟩ t - t' - h
  have h2 := congrFun h (Fin.last s)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, incl_last, apex_last] at h2
  have htt : t = t' := by linarith
  subst htt
  rcases eq_or_ne t 0 with rfl | ht
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, smul_right_injective _ ht (add_right_cancel h)⟩

/-- The last coordinate of a convex combination. -/
theorem last_eq_sum {t : Finset (Fin (s + 1) → ℝ)} {w : (Fin (s + 1) → ℝ) → ℝ}
    {y : Fin (s + 1) → ℝ} (hwx : ∑ v ∈ t, w v • v = y) :
    y (Fin.last s) = ∑ v ∈ t, w v * v (Fin.last s) := by
  rw [← hwx, Finset.sum_apply]
  rfl

/-- A point at height `0` of a simplex whose vertices other than the apex are at height `0` lies
in the face opposite the apex. -/
theorem exists_face_ne_apex {t : Finset (Fin (s + 1) → ℝ)} {y : Fin (s + 1) → ℝ}
    (ht : ∀ v ∈ t, v ≠ apex s → v (Fin.last s) = 0) (hy : y ∈ convexHull ℝ (t : Set _))
    (hy0 : y (Fin.last s) = 0) :
    ∃ τ ⊆ t, (∀ v ∈ τ, v ≠ apex s) ∧ y ∈ convexHull ℝ (τ : Set (Fin (s + 1) → ℝ)) := by
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.1 hy
  have hterm : ∀ v ∈ t, 0 ≤ w v * v (Fin.last s) := fun v hv => by
    by_cases hva : v = apex s
    · rw [hva, apex_last, mul_one]
      exact hva ▸ hw0 v hv
    · rw [ht v hv hva, mul_zero]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 ((last_eq_sum hwx).symm.trans hy0)
  exact exists_face_of_weights (p := fun v => v ≠ apex s) hw0 hw1 hwx fun v hv hva => by
    obtain rfl := not_not.1 hva
    have := hz _ hv
    rwa [apex_last, mul_one] at this

theorem image_convexHull_incl (S : Set (Fin s → ℝ)) :
    incl s '' convexHull ℝ S = convexHull ℝ (incl s '' S) :=
  (incl s : (Fin s → ℝ) →L[ℝ] _).toLinearMap.image_convexHull S

/-! ### The complexes -/

/-- `K × 0`. -/
def inclCx (K : SimplicialComplex ℝ (Fin s → ℝ)) : SimplicialComplex ℝ (Fin (s + 1) → ℝ) :=
  K.map (incl s) incl_injective.injOn fun _ _ =>
    ⟨((incl s : (Fin s → ℝ) →L[ℝ] (Fin (s + 1) → ℝ)) : (Fin s → ℝ) →ₗ[ℝ] _).toAffineMap,
      fun _ _ => rfl⟩

theorem space_inclCx (K : SimplicialComplex ℝ (Fin s → ℝ)) :
    (inclCx K).space = incl s '' K.space :=
  SimplicialComplex.space_map

theorem mem_inclCx_faces {K : SimplicialComplex ℝ (Fin s → ℝ)} {t : Finset (Fin (s + 1) → ℝ)} :
    t ∈ (inclCx K).faces ↔ ∃ σ ∈ K.faces, incl s '' (σ : Set (Fin s → ℝ)) = t :=
  SimplicialComplex.mem_map_faces

theorem image_mem_inclCx_faces {K : SimplicialComplex ℝ (Fin s → ℝ)} {σ : Finset (Fin s → ℝ)}
    (hσ : σ ∈ K.faces) : σ.image (incl s) ∈ (inclCx K).faces := by
  classical
  exact SimplicialComplex.image_mem_map_faces hσ

theorem inclCx_mono {J K : SimplicialComplex ℝ (Fin s → ℝ)} (h : J ≤ K) : inclCx J ≤ inclCx K :=
  fun _ ht => by
    obtain ⟨σ, hσ, hσt⟩ := mem_inclCx_faces.1 ht
    exact mem_inclCx_faces.2 ⟨σ, h hσ, hσt⟩

theorem finite_inclCx {K : SimplicialComplex ℝ (Fin s → ℝ)} (hK : K.faces.Finite) :
    (inclCx K).faces.Finite :=
  SimplicialComplex.finite_faces_map hK

theorem last_of_mem_inclCx_faces {K : SimplicialComplex ℝ (Fin s → ℝ)}
    {t : Finset (Fin (s + 1) → ℝ)} (ht : t ∈ (inclCx K).faces) {v : Fin (s + 1) → ℝ}
    (hv : v ∈ t) : v (Fin.last s) = 0 := by
  obtain ⟨σ, -, hσt⟩ := mem_inclCx_faces.1 ht
  obtain ⟨u, -, rfl⟩ := (hσt.symm ▸ hv : v ∈ incl s '' (σ : Set (Fin s → ℝ)))
  exact incl_last u

theorem last_of_mem_space_inclCx {K : SimplicialComplex ℝ (Fin s → ℝ)} {y : Fin (s + 1) → ℝ}
    (hy : y ∈ (inclCx K).space) : y (Fin.last s) = 0 := by
  rw [space_inclCx] at hy
  obtain ⟨x, -, rfl⟩ := hy
  exact incl_last x

/-- The apex is a cone apex for `J × 0`. -/
theorem isConeApex (J : SimplicialComplex ℝ (Fin s → ℝ)) : (inclCx J).IsConeApex (apex s) where
  notMem_space h := by
    have := last_of_mem_space_inclCx h
    rw [apex_last] at this
    exact one_ne_zero this
  eq_of_mem_segment x y hx hy hxy := by
    obtain ⟨a, b, -, hb, hab, rfl⟩ := hxy
    have h0 := last_of_mem_space_inclCx hx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, apex_last,
      last_of_mem_space_inclCx hy] at h0
    have ha : a = 0 := by linarith
    have hb1 : b = 1 := by linarith
    rw [ha, hb1, zero_smul, one_smul, zero_add]

/-- The cone on `J × 0` from the apex. -/
def coneCx (J : SimplicialComplex ℝ (Fin s → ℝ)) : SimplicialComplex ℝ (Fin (s + 1) → ℝ) :=
  (inclCx J).cone (apex s) (isConeApex J)

/-- A simplex of the cone: its vertices other than the apex are at height `0`, and a point of
it at height `0` lies in a simplex of `J × 0` inside it. -/
theorem coneCx_face {J : SimplicialComplex ℝ (Fin s → ℝ)} {t : Finset (Fin (s + 1) → ℝ)}
    (ht : t ∈ (coneCx J).faces) {y : Fin (s + 1) → ℝ} (hy : y ∈ convexHull ℝ (t : Set _))
    (hy0 : y (Fin.last s) = 0) :
    t.erase (apex s) ∈ (inclCx J).faces ∧
      y ∈ convexHull ℝ ((t.erase (apex s) : Finset _) : Set (Fin (s + 1) → ℝ)) := by
  obtain ⟨-, hte⟩ := (SimplicialComplex.mem_cone_faces _).1 ht
  have hv : ∀ v ∈ t, v ≠ apex s → v (Fin.last s) = 0 := fun v hv hva => by
    rcases hte with he | he
    · have : v ∈ t.erase (apex s) := Finset.mem_erase.2 ⟨hva, hv⟩
      rw [he] at this
      simp at this
    · exact last_of_mem_inclCx_faces he (Finset.mem_erase.2 ⟨hva, hv⟩)
  obtain ⟨τ, hτt, hτa, hyτ⟩ := exists_face_ne_apex hv hy hy0
  have hτe : τ ⊆ t.erase (apex s) := fun v hv => Finset.mem_erase.2 ⟨hτa v hv, hτt hv⟩
  have hyτ' := convexHull_mono (by exact_mod_cast hτe) hyτ
  rcases hte with he | he
  · rw [he] at hyτ'
    simp at hyτ'
  · exact ⟨he, hyτ'⟩

theorem compat {J T : SimplicialComplex ℝ (Fin s → ℝ)} (hJT : J ≤ T)
    {a b : Finset (Fin (s + 1) → ℝ)} (ha : a ∈ (inclCx T).faces) (hb : b ∈ (coneCx J).faces) :
    convexHull ℝ (a : Set (Fin (s + 1) → ℝ)) ∩ convexHull ℝ (b : Set _) ⊆
      convexHull ℝ ((a : Set _) ∩ b) := by
  rintro y ⟨hya, hyb⟩
  have hy0 : y (Fin.last s) = 0 :=
    last_of_mem_space_inclCx ((inclCx T).convexHull_subset_space ha hya)
  obtain ⟨he, hye⟩ := coneCx_face hb hyb hy0
  have := (inclCx T).inter_subset_convexHull ha (inclCx_mono hJT he) ⟨hya, hye⟩
  refine convexHull_mono ?_ this
  rintro v ⟨hva, hvb⟩
  exact ⟨hva, Finset.mem_of_mem_erase hvb⟩

/-- The triangulation `T × 0 ∪ e * (J × 0)` of `M × 0 ∪ e * (L × 0)`. -/
def sphereCx {J T : SimplicialComplex ℝ (Fin s → ℝ)} (hJT : J ≤ T) :
    SimplicialComplex ℝ (Fin (s + 1) → ℝ) :=
  SimplicialComplex.glue (fun b : Bool => cond b (inclCx T) (coneCx J)) fun i j a b ha hb => by
    cases i <;> cases j
    · exact (coneCx J).inter_subset_convexHull ha hb
    · intro y hy
      have := compat hJT hb ha ⟨hy.2, hy.1⟩
      rwa [Set.inter_comm (b : Set (Fin (s + 1) → ℝ))] at this
    · exact compat hJT ha hb
    · exact (inclCx T).inter_subset_convexHull ha hb

variable {J T : SimplicialComplex ℝ (Fin s → ℝ)} (hJT : J ≤ T)

theorem mem_sphereCx_faces {t : Finset (Fin (s + 1) → ℝ)} :
    t ∈ (sphereCx hJT).faces ↔ t ∈ (inclCx T).faces ∨ t ∈ (coneCx J).faces := by
  rw [sphereCx, SimplicialComplex.mem_glue_faces, Bool.exists_bool]
  exact or_comm

theorem inclCx_le : inclCx T ≤ sphereCx hJT := fun _ ht => (mem_sphereCx_faces hJT).2 (.inl ht)

theorem space_sphereCx :
    (sphereCx hJT).space = (inclCx T).space ∪ (coneCx J).space := by
  rw [sphereCx, SimplicialComplex.space_glue]
  ext y
  simp only [mem_iUnion, Bool.exists_bool, Bool.cond_false, Bool.cond_true, mem_union]
  exact or_comm

theorem finite_sphereCx (hT : T.faces.Finite) : (sphereCx hJT).faces.Finite := by
  have hJ : J.faces.Finite := hT.subset hJT
  refine ((finite_inclCx hT).union
    ((SimplicialComplex.finite_faces_cone_iff (K := inclCx J) (p := apex s) (isConeApex J)).2
      (finite_inclCx hJ))).subset fun t ht => ?_
  exact (mem_sphereCx_faces hJT).1 ht

/-- A point of the sphere at height `0` lies in `M × 0`. -/
theorem mem_incl_of_last {y : Fin (s + 1) → ℝ} (hy : y ∈ (sphereCx hJT).space)
    (hy0 : y (Fin.last s) = 0) : y ∈ incl s '' T.space := by
  rw [space_sphereCx] at hy
  rcases hy with hy | hy
  · exact space_inclCx T ▸ hy
  · obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.1 hy
    obtain ⟨he, hye⟩ := coneCx_face ht hyt hy0
    exact space_inclCx T ▸ (inclCx T).convexHull_subset_space (inclCx_mono hJT he) hye

/-- **Fullness survives**: a full subcomplex `X` of `T` gives the full subcomplex `X × 0`. -/
theorem isFullSub_incl {X : Set (Fin s → ℝ)} (hX : IsFullSub X T) :
    IsFullSub (incl s '' X) (sphereCx hJT) := by
  classical
  obtain ⟨JX, hJX, hJXT⟩ := hX
  have hspace : (inclCx JX).space = incl s '' X := by rw [space_inclCx, hJX.2]
  -- the condition for a simplex of `T × 0`
  have key : ∀ ρ ∈ (inclCx T).faces, ∀ y ∈ convexHull ℝ (ρ : Set (Fin (s + 1) → ℝ)),
      y ∈ incl s '' X → ∃ τ ∈ (inclCx JX).faces, τ ⊆ ρ ∧
        y ∈ convexHull ℝ (τ : Set (Fin (s + 1) → ℝ)) ∧ ∀ v ∈ ρ, v ∈ incl s '' X → v ∈ τ := by
    intro ρ hρ y hyρ hyX
    obtain ⟨σ, hσ, hσρ⟩ := mem_inclCx_faces.1 hρ
    rw [← hσρ, ← image_convexHull_incl] at hyρ
    obtain ⟨x', hx'σ, rfl⟩ := hyρ
    obtain ⟨x, hxX, hxx⟩ := hyX
    have : x = x' := incl_injective hxx
    subst this
    obtain ⟨τ₀, hτ₀, hτ₀σ, hxτ₀, hτ₀v⟩ := hJXT.2 σ hσ x hx'σ (hJX.2 ▸ hxX)
    refine ⟨τ₀.image (incl s), image_mem_inclCx_faces hτ₀, fun v hv => ?_, ?_, fun v hv hvX => ?_⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
      rw [← Finset.mem_coe, ← hσρ]
      exact mem_image_of_mem _ (hτ₀σ hu)
    · rw [Finset.coe_image, ← image_convexHull_incl]
      exact mem_image_of_mem _ hxτ₀
    · rw [← Finset.mem_coe, ← hσρ] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      rw [incl_injective.mem_set_image] at hvX
      exact Finset.mem_image_of_mem _ (hτ₀v u hu (hJX.2 ▸ hvX))
  refine ⟨inclCx JX, ⟨finite_inclCx hJX.1, hspace⟩,
    ⟨fun t ht => inclCx_le hJT (inclCx_mono hJXT.1 ht), fun σ' hσ' y hyσ' hyJ => ?_⟩⟩
  rw [hspace] at hyJ
  rcases (mem_sphereCx_faces hJT).1 hσ' with h1 | h2
  · obtain ⟨τ, hτ, hτσ, hyτ, hv⟩ := key σ' h1 y hyσ' hyJ
    exact ⟨τ, hτ, hτσ, hyτ, fun v hvσ hvJ => hv v hvσ (hspace ▸ hvJ)⟩
  · obtain ⟨x, hxX, rfl⟩ := hyJ
    obtain ⟨he, hye⟩ := coneCx_face h2 hyσ' (incl_last x)
    obtain ⟨τ, hτ, hτσ, hyτ, hv⟩ := key _ (inclCx_mono hJT he) _ hye (mem_image_of_mem _ hxX)
    refine ⟨τ, hτ, hτσ.trans (Finset.erase_subset _ _), hyτ, fun v hvσ hvJ => ?_⟩
    rw [hspace] at hvJ
    refine hv v (Finset.mem_erase.2 ⟨fun hva => apex_notMem_image X (hva ▸ hvJ), hvσ⟩) hvJ
/-- The vertices of a cone simplex other than the apex lie in `L × 0`. -/
theorem coneCx_vertex {t : Finset (Fin (s + 1) → ℝ)} (ht : t ∈ (coneCx J).faces)
    {v : Fin (s + 1) → ℝ} (hv : v ∈ t) (hva : v ≠ apex s) : ∃ u ∈ J.space, incl s u = v := by
  obtain ⟨-, hte⟩ := (SimplicialComplex.mem_cone_faces _).1 ht
  have hve : v ∈ t.erase (apex s) := Finset.mem_erase.2 ⟨hva, hv⟩
  rcases hte with he | he
  · rw [he] at hve
    simp at hve
  · have := (inclCx J).subset_space he (Finset.mem_coe.2 hve)
    rwa [space_inclCx] at this

theorem space_coneCx (hL : J.space.Nonempty) :
    (coneCx J).space = coneSet (apex s) (incl s '' J.space) := by
  rw [coneCx, SimplicialComplex.space_cone, space_inclCx, ← coneSet_eq_convexJoin]
  obtain ⟨x, hx⟩ := hL
  exact insert_eq_of_mem ⟨incl s x, mem_image_of_mem _ hx, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩

/-- **A ball and the cone on its boundary form a sphere.** -/
theorem isPLSphere_union_coneSet {m : ℕ} {M : Set (Fin s → ℝ)} (hM : IsPLBallE (m + 1) M) :
    IsPLSphere (m + 1)
      (incl s '' M ∪ coneSet (apex s) (incl s '' plBoundary (m + 1) M)) := by
  set L := plBoundary (m + 1) M with hLdef
  have hL : IsPLSphere m (incl s '' L) :=
    hM.isPLSphere_plBoundary.of_plEquiv (plEquivZeroExt (Nat.le_succ s) L)
  have hci := isConeInjective_apex L
  obtain ⟨φ⟩ := hL.nonempty_plEquiv_crossSphere
  obtain ⟨Φ, hΦ, -, -⟩ := exists_coneExtension_model_zero φ hci
  obtain ⟨e₀⟩ := hM
  obtain ⟨c⟩ := isPLBall_crossBall (m + 1)
  set e₁ : PLEquiv (crossBall (m + 1)) (incl s '' M) :=
    (c.symm.trans e₀).trans (plEquivZeroExt (Nat.le_succ s) M)
  set z : crossBall (m + 1) := ⟨0, by simp [mem_crossBall, l1Norm_zero]⟩
  have hz : (z : Fin (m + 1) → ℝ) ∉ crossSphere (m + 1) := by simp [z, crossSphere]
  have h₁ : IsStdBallPair (m + 1) 0 (incl s '' M) {(e₁.toHomeomorph z : Fin (s + 1) → ℝ)} := by
    refine ⟨Nat.zero_le _, singleton_subset_iff.2 (e₁.toHomeomorph z).2, e₁, fun x => ?_⟩
    rw [coordSub_zero, mem_singleton_iff, mem_singleton_iff]
    constructor
    · intro hx
      rw [e₁.toHomeomorph.injective (Subtype.ext hx)]
    · intro hx
      rw [show x = z from Subtype.ext hx]
  have hapex : apex s ∈ coneSet (apex s) (incl s '' L) := by
    obtain ⟨y, hy⟩ := hL.nonempty
    exact ⟨y, hy, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have h₂ : IsStdBallPair (m + 1) 0 (coneSet (apex s) (incl s '' L)) {apex s} :=
    ⟨Nat.zero_le _, singleton_subset_iff.2 hapex, Φ, hΦ⟩
  have hM' : IsPLBallE (m + 1) M := ⟨e₀⟩
  have hbd₁ : plBoundary (m + 1) (incl s '' M) = incl s '' L := by
    rw [(plEquivZeroExt (Nat.le_succ s) M).plBoundary_target hM']
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, plBoundary_subset _ _ hx⟩, hx, rfl⟩
  have hbd₂ : plBoundary (m + 1) (coneSet (apex s) (incl s '' L)) = incl s '' L :=
    plBoundary_coneSet hL hci
  have hB : incl s '' M ∩ coneSet (apex s) (incl s '' L) = plBoundary (m + 1) (incl s '' M) := by
    rw [hbd₁]
    ext y
    constructor
    · rintro ⟨⟨x, -, rfl⟩, ⟨_, ⟨l, hl, rfl⟩, t, -, hyt⟩⟩
      have h2 := congrFun hyt (Fin.last s)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, incl_last, apex_last] at h2
      have ht1 : t = 1 := by linarith
      rw [ht1, one_smul, sub_self, zero_smul, add_zero] at hyt
      exact ⟨l, hl, hyt.symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_image_of_mem _ (plBoundary_subset _ _ hx),
        ⟨_, mem_image_of_mem _ hx, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩⟩
  have hD : {(e₁.toHomeomorph z : Fin (s + 1) → ℝ)} ∩ plBoundary (m + 1) (incl s '' M) =
      {apex s} ∩ plBoundary (m + 1) (coneSet (apex s) (incl s '' L)) := by
    rw [hbd₂]
    have h1 : (e₁.toHomeomorph z : Fin (s + 1) → ℝ) ∉ plBoundary (m + 1) (incl s '' M) := by
      rw [e₁.image_plBoundary (isPLBall_crossBall (m + 1)), plBoundary_crossBall]
      exact hz
    rw [singleton_inter_eq_empty.2 h1, singleton_inter_eq_empty.2 (apex_notMem_image L)]
  obtain ⟨-, -, e, -⟩ := h₁.isStdSpherePair_union h₂ hB (hbd₂.trans hbd₁.symm) hD
  exact (isPLSphere_crossSphere (m + 1)).of_plEquiv e

end SignedCutBall

open SignedCutBall in
/-- **Lemma 1 for balls from Lemma 1 for spheres.** -/
theorem signedCutBallStmt_of_sphere (hS : ∀ m, SignedCutSphereStmt m) : SignedCutBallStmt := by
  classical
  intro m s M C B A T h hM hT hbd hcone hCM hdim hAB hC hA hCA hh
  have hAC : A ⊆ C := hAB.trans hcone.subset
  have hpos : C \ A ⊆ {x | 0 < h x} := fun x hx => hh.pos_of_mem hC hA hx.1 hx.2
  have hthird : {x ∈ M | 0 ≤ h x} ∩ plBoundary m M = C ∩ plBoundary m M := by
    have := hh.inter_nonneg hC hA hAC hbd fun x hx => hCA ⟨hx.2, hx.1⟩
    rw [hT.2, Set.inter_comm (plBoundary m M)] at this
    exact this
  refine ⟨?_, hpos, hthird⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (pos_of_isPLCone_of_dimLE hcone hdim).ne'
  obtain ⟨J, hJT, hJ⟩ := hbd
  set L := plBoundary (m + 1) M
  set T' := sphereCx hJT
  have hT'f := finite_sphereCx hJT hT.1
  have hLne : J.space.Nonempty := hJ.2 ▸ hM.isPLSphere_plBoundary.nonempty
  have hM' : T'.space = incl s '' M ∪ coneSet (apex s) (incl s '' L) := by
    rw [space_sphereCx, space_inclCx, space_coneCx hLne, hT.2, hJ.2]
  -- the signed function of the sphere
  set val : (Fin (s + 1) → ℝ) → ℝ := fun v =>
    if v ∈ incl s '' A then 0 else if v ∈ incl s '' C then 1 else -1 with hval
  have : Finite T'.faces := hT'f.to_subtype
  obtain ⟨h', -, hh'v, hh'a⟩ :=
    SimplicialComplex.exists_continuousOn_simplexwise_affine T' (locallyFinite_of_finite _) val
  have hh' : IsSignedFn T' (incl s '' C) (incl s '' A) h' :=
    ⟨fun t ht => by
      obtain ⟨g, -, hg⟩ := hh'a t ht
      exact ⟨g.toAffineMap, hg⟩, fun v hv' => hh'v hv'⟩
  -- `h'` extends `h`
  have hcomp : ∀ x ∈ M, h' (incl s x) = h x := by
    intro x hx
    refine SimplicialComplex.eqOn_of_simplexwise_affine (K := T) (f := h' ∘ incl s) (g := h)
      (fun σ hσ => ?_) hh.1 (fun v hv => ?_) (hT.2 ▸ hx)
    · obtain ⟨g, hg⟩ := hh'.1 _ (inclCx_le hJT (image_mem_inclCx_faces hσ))
      refine ⟨g.comp (incl s : (Fin s → ℝ) →L[ℝ] _).toLinearMap.toAffineMap, fun y hy => ?_⟩
      have : incl s y ∈ convexHull ℝ ((σ.image (incl s) : Finset _) : Set (Fin (s + 1) → ℝ)) := by
        rw [Finset.coe_image, ← image_convexHull_incl]
        exact mem_image_of_mem _ hy
      exact hg this
    · have hv' := image_mem_inclCx_faces (K := T) hv
      rw [Finset.image_singleton] at hv'
      have hvT : incl s v ∈ T'.vertices := inclCx_le hJT hv'
      simp only [Function.comp_apply]
      rw [hh'.2 _ hvT, hh.2 v hv]
      simp only [incl_injective.mem_set_image]
  -- `h' < 0` off `M × 0`
  have hneg : ∀ y ∈ T'.space, y (Fin.last s) ≠ 0 → h' y < 0 := by
    intro y hy hy0
    obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.1 hy
    rcases (mem_sphereCx_faces hJT).1 ht with h1 | h2
    · exact absurd (last_of_mem_space_inclCx ((inclCx T).convexHull_subset_space h1 hyt)) hy0
    obtain ⟨w, hw0, -, hwx, hhy⟩ := hh'.exists_weights ht hyt
    have hlast := last_eq_sum hwx
    have hvt : ∀ v ∈ t, 0 ≤ v (Fin.last s) ∧ h' v ≤ -v (Fin.last s) := by
      intro v hv
      rw [hh'v (mem_vertices_of_mem_face ht hv)]
      by_cases hva : v = apex s
      · subst hva
        have e : val (apex s) = -1 := by
          rw [hval]
          dsimp only
          split_ifs with h1 h2
          · exact absurd h1 (apex_notMem_image A)
          · exact absurd h2 (apex_notMem_image C)
          · rfl
        rw [e, apex_last]
        norm_num
      · obtain ⟨u, huL, rfl⟩ := coneCx_vertex h2 hv hva
        simp only [val, incl_injective.mem_set_image, incl_last]
        refine ⟨le_rfl, ?_⟩
        split_ifs with huA huC
        · norm_num
        · exact absurd (hCA ⟨huC, hJ.2 ▸ huL⟩) huA
        · norm_num
    have hnn : 0 ≤ y (Fin.last s) := hlast ▸ Finset.sum_nonneg fun v hv =>
      mul_nonneg (hw0 v hv) (hvt v hv).1
    have hle : h' y ≤ -y (Fin.last s) := by
      rw [hhy, hlast, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun v hv => ?_
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (hvt v hv).2 (hw0 v hv)
    linarith [lt_of_le_of_ne hnn (Ne.symm hy0)]
  -- the sublevel sets
  have hinM : ∀ x ∈ M, incl s x ∈ T'.space := fun x hx => by
    rw [space_sphereCx, space_inclCx, hT.2]
    exact Or.inl (mem_image_of_mem _ hx)
  have hsub : {y ∈ T'.space | -h' y ≤ 0} = incl s '' {x ∈ M | -h x ≤ 0} := by
    ext y
    constructor
    · rintro ⟨hy, hy0⟩
      have hlast : y (Fin.last s) = 0 := by
        by_contra hne
        linarith [hneg y hy hne]
      obtain ⟨x, hx, rfl⟩ := mem_incl_of_last hJT hy hlast
      rw [hT.2] at hx
      exact ⟨x, ⟨hx, by rwa [hcomp x hx] at hy0⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
      exact ⟨hinM x hx, by rwa [hcomp x hx]⟩
  -- the sphere case
  have hsph : IsPLSphere (m + 1) T'.space := hM' ▸ isPLSphere_union_coneSet hM
  have hcone' : IsPLCone (incl s '' C) (incl s '' B) :=
    hcone.of_pairPLHomeomorphic (image_mono hcone.subset)
      ⟨plEquivZeroExt (Nat.le_succ s) C, fun x => incl_injective.mem_set_image⟩
  have hCM' : incl s '' C ⊆ T'.space := by
    rintro _ ⟨x, hx, rfl⟩
    exact hinM x (hCM hx)
  have hdim' : DimLE (incl s '' C) (((m + 1 : ℕ) : ℤ) - 1) :=
    hdim.image ((incl s : (Fin s → ℝ) →L[ℝ] _).toLinearMap.toAffineMap)
  obtain ⟨hball, -⟩ := hS (m + 1) (s + 1) T'.space (incl s '' C) (incl s '' B) (incl s '' A) T' h'
    hsph ⟨hT'f, rfl⟩ hcone' hCM' hdim' (image_mono hAB) (isFullSub_incl hJT hC)
    (isFullSub_incl hJT hA) hh'
  obtain ⟨a, ha, hinj, him, hlv⟩ := hball
  have haM : ∀ u ∈ Cube (m + 1), ∃ x ∈ M, -h x ≤ 0 ∧ incl s x = a u := fun u hu => by
    have : a u ∈ {y ∈ T'.space | -h' y ≤ 0} := him ▸ mem_image_of_mem a hu
    rw [hsub] at this
    obtain ⟨x, ⟨hx, hx0⟩, hxa⟩ := this
    exact ⟨x, hx, hx0, hxa⟩
  refine ⟨proj s ∘ a, ((TauCeti.isPLOn_continuousAffineMap (proj s).toContinuousAffineMap univ).comp
    ha.isPLOn fun _ _ => mem_univ _).isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
      (isCompact_closedBall _ _), fun u hu v hv huv => hinj hu hv ?_, ?_, fun u hu => ?_⟩
  · obtain ⟨x, -, -, hx⟩ := haM u hu
    obtain ⟨x', -, -, hx'⟩ := haM v hv
    simp only [Function.comp_apply, ← hx, ← hx', proj_incl] at huv
    rw [← hx, ← hx', huv]
  · rw [Set.image_comp, him, hsub, Set.image_image]
    simp only [proj_incl, Set.image_id']
  · obtain ⟨x, hx, -, hxa⟩ := haM u hu
    rw [← hlv u hu, Function.comp_apply, ← hxa, proj_incl]
    show -h x = 0 ↔ -h' (incl s x) = 0
    rw [hcomp x hx]

end TopComb
