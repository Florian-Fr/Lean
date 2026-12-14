module

public import TopComb.PLMfd.Sphere
public import TauCeti.Topology.PL.Cone
public import TauCeti.Topology.PL.Compact
public import TauCeti.Topology.PL.Product
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Combinatorial
public import Mathlib.Algebra.Order.Archimedean.Real.Hom

@[expose] public section

/-!
# Joins of PL balls and spheres

## Main definitions

* `TopComb.joinPt x y t = ((1 - t) • x, t • y, t)` and `TopComb.joinSet S T ⊆ E × F × ℝ`: the
  **join** of `S ⊆ E` and `T ⊆ F`, placed in skew position (`S` at height `0`, `T` at height `1`).
* `TopComb.joinMap f g`: the join of two maps, `joinPt x y t ↦ joinPt (f x) (g y) t`.

## Main results

* `TopComb.isPLOn_joinMap`: the join of PL maps on compact sets is PL. It is built from two copies of
  TauCeti's radial extension `coneMap`.
* `TopComb.PLEquiv.nonempty_join`: joins of PL homeomorphisms are PL homeomorphisms.
* `TopComb.nonempty_plEquiv_joinSet_realizedCoords`: the join of the coordinate realizations of `A`
  and `B` is PL homeomorphic (by a linear map) to the realization of the abstract join `A * B`.
* `TopComb.IsPLSphere.join`, `TopComb.IsPLSphere.join_ball`, `TopComb.IsPLBallE.join`: **`S^p * S^q` is a
  PL `(p+q+1)`-sphere, `S^p * B^q` and `B^p * B^q` are PL `(p+q+1)`-balls.** They follow from
  TauCeti's combinatorial joins (`IsCombinatorialSphere.join` etc.).
-/

noncomputable section

open Set TauCeti TopComb PreAbstractSimplicialComplex

namespace TopComb

section General

variable {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']

/-- The point at parameter `t` on the join segment from `x` (height `0`) to `y` (height `1`). -/
def joinPt (x : E) (y : F) (t : ℝ) : E × F × ℝ := ((1 - t) • x, t • y, t)

/-- The **join** of `S ⊆ E` and `T ⊆ F` in `E × F × ℝ`. -/
def joinSet (S : Set E) (T : Set F) : Set (E × F × ℝ) :=
  {z | ∃ x ∈ S, ∃ y ∈ T, ∃ t ∈ Icc (0 : ℝ) 1, z = joinPt x y t}

/-- The **join of two maps**. -/
def joinMap (f : E → E') (g : F → F') (z : E × F × ℝ) : E' × F' × ℝ :=
  ((1 - z.2.2) • f ((1 - z.2.2)⁻¹ • z.1), z.2.2 • g (z.2.2⁻¹ • z.2.1), z.2.2)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
private theorem smul_apply_inv_smul_smul (f : E → E') (x : E) (t : ℝ) :
    t • f (t⁻¹ • (t • x)) = t • f x := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [inv_smul_smul₀ ht]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ E']
  [FiniteDimensional ℝ F'] in
@[simp]
theorem joinMap_joinPt (f : E → E') (g : F → F') (x : E) (y : F) (t : ℝ) :
    joinMap f g (joinPt x y t) = joinPt (f x) (g y) t := by
  simp only [joinMap, joinPt]
  rw [smul_apply_inv_smul_smul, smul_apply_inv_smul_smul]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ E']
  [FiniteDimensional ℝ F'] in
theorem mapsTo_joinMap {f : E → E'} {g : F → F'} {S : Set E} {T : Set F} {S' : Set E'}
    {T' : Set F'} (hf : MapsTo f S S') (hg : MapsTo g T T') :
    MapsTo (joinMap f g) (joinSet S T) (joinSet S' T') := by
  rintro _ ⟨x, hx, y, hy, t, ht, rfl⟩
  rw [joinMap_joinPt]
  exact ⟨f x, hf hx, g y, hg hy, t, ht, rfl⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ E']
  [FiniteDimensional ℝ F'] in
theorem leftInvOn_joinMap {f : E → E'} {g : F → F'} {f' : E' → E} {g' : F' → F} {S : Set E}
    {T : Set F} (hf : LeftInvOn f' f S) (hg : LeftInvOn g' g T) :
    LeftInvOn (joinMap f' g') (joinMap f g) (joinSet S T) := by
  rintro _ ⟨x, hx, y, hy, t, -, rfl⟩
  rw [joinMap_joinPt, joinMap_joinPt, hf hx, hg hy]

/-- Left cone coordinates of a join point: `z ↦ (z.1, 1 - z.2.2)`. -/
def joinConeLeft : (E × F × ℝ) →ᴬ[ℝ] (E × ℝ) :=
  ((ContinuousLinearMap.fst ℝ E (F × ℝ)).prod
      (-((ContinuousLinearMap.snd ℝ F ℝ).comp
        (ContinuousLinearMap.snd ℝ E (F × ℝ))))).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (E × F × ℝ) ((0 : E), (1 : ℝ))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem joinConeLeft_apply (z : E × F × ℝ) : joinConeLeft z = (z.1, 1 - z.2.2) := by
  refine Prod.ext ?_ ?_
  · simp [joinConeLeft]
  · simp [joinConeLeft]
    ring

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
private theorem coneMap_mem {S : Set E} {x : E} (hx : x ∈ S) {s : ℝ} (hs : 0 ≤ s) :
    (s • x, s) ∈ S.cone ℝ := by
  rcases hs.lt_or_eq with hs | rfl
  · exact (smul_mem_cone_iff x hs).2 hx
  · exact Set.mem_cone.2 (.inl (Prod.ext (zero_smul ℝ x) rfl))

omit [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F'] in
/-- **The join of PL maps on compact sets is PL.** -/
theorem isPLOn_joinMap {f : E → E'} {g : F → F'} {S : Set E} {T : Set F} (hf : TauCeti.IsPLOn f S)
    (hS : IsCompact S) (hg : TauCeti.IsPLOn g T) (hT : IsCompact T) :
    TauCeti.IsPLOn (joinMap f g) (joinSet S T) := by
  have hcf : TauCeti.IsPLOn (coneMap ℝ f) (S.cone ℝ) :=
    (hf.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hS).coneMap.isPLOn
  have hcg : TauCeti.IsPLOn (coneMap ℝ g) (T.cone ℝ) :=
    (hg.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hT).coneMap.isPLOn
  have hL : joinSet S T ⊆ joinConeLeft ⁻¹' S.cone ℝ := by
    rintro _ ⟨x, hx, y, -, t, ⟨-, ht1⟩, rfl⟩
    rw [mem_preimage, joinConeLeft_apply]
    exact coneMap_mem hx (sub_nonneg.2 ht1)
  have hR : joinSet S T ⊆ (ContinuousLinearMap.snd ℝ E (F × ℝ)).toContinuousAffineMap ⁻¹'
      T.cone ℝ := by
    rintro _ ⟨x, -, y, hy, t, ⟨ht0, -⟩, rfl⟩
    exact coneMap_mem hy ht0
  have h1 : TauCeti.IsPLOn (fun z : E × F × ℝ => (coneMap ℝ f (joinConeLeft z)).1) (joinSet S T) :=
    (isPLOn_continuousAffineMap (ContinuousLinearMap.fst ℝ E' ℝ).toContinuousAffineMap univ).comp
      (hcf.comp (isPLOn_continuousAffineMap _ _) hL) fun _ _ => mem_univ _
  have h2 : TauCeti.IsPLOn (fun z : E × F × ℝ =>
      (coneMap ℝ g ((ContinuousLinearMap.snd ℝ E (F × ℝ)).toContinuousAffineMap z)).1)
      (joinSet S T) :=
    (isPLOn_continuousAffineMap (ContinuousLinearMap.fst ℝ F' ℝ).toContinuousAffineMap univ).comp
      (hcg.comp (isPLOn_continuousAffineMap _ _) hR) fun _ _ => mem_univ _
  have h3 : TauCeti.IsPLOn (fun z : E × F × ℝ => z.2.2) (joinSet S T) :=
    isPLOn_continuousAffineMap ((ContinuousLinearMap.snd ℝ F ℝ).comp
      (ContinuousLinearMap.snd ℝ E (F × ℝ))).toContinuousAffineMap _
  refine (h1.prodMk (h2.prodMk h3)).congr fun z _ => ?_
  simp [joinMap, coneMap_fst, joinConeLeft_apply]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- PL homeomorphisms carry compact sets to compact sets. -/
theorem PLEquiv.isCompact {X : Set E} {Y : Set E'} (e : PLEquiv X Y) (hX : IsCompact X) :
    IsCompact Y := by
  have : CompactSpace X := isCompact_iff_compactSpace.1 hX
  have h := isCompact_range (continuous_subtype_val.comp e.toHomeomorph.continuous)
  rwa [e.toHomeomorph.surjective.range_comp, Subtype.range_coe] at h

/-- **Joins of PL homeomorphisms** of compact sets are PL homeomorphisms. -/
theorem PLEquiv.nonempty_join {S : Set E} {T : Set F} {S' : Set E'} {T' : Set F'}
    (e : PLEquiv S S') (e' : PLEquiv T T') (hS : IsCompact S) (hT : IsCompact T) :
    Nonempty (PLEquiv (joinSet S T) (joinSet S' T')) := by
  obtain ⟨f, f', hf, hf', hfe, hf'e⟩ := e.exists_maps
  obtain ⟨g, g', hg, hg', hge, hg'e⟩ := e'.exists_maps
  have hmf : MapsTo f S S' := fun x hx => by
    rw [hfe ⟨x, hx⟩]; exact Subtype.coe_prop _
  have hmf' : MapsTo f' S' S := fun x hx => by
    rw [hf'e ⟨x, hx⟩]; exact Subtype.coe_prop _
  have hmg : MapsTo g T T' := fun x hx => by
    rw [hge ⟨x, hx⟩]; exact Subtype.coe_prop _
  have hmg' : MapsTo g' T' T := fun x hx => by
    rw [hg'e ⟨x, hx⟩]; exact Subtype.coe_prop _
  have hif : LeftInvOn f' f S := fun x hx => by
    rw [hfe ⟨x, hx⟩, hf'e (e.toHomeomorph ⟨x, hx⟩), Homeomorph.symm_apply_apply]
  have hif' : LeftInvOn f f' S' := fun x hx => by
    rw [hf'e ⟨x, hx⟩, hfe (e.toHomeomorph.symm ⟨x, hx⟩), Homeomorph.apply_symm_apply]
  have hig : LeftInvOn g' g T := fun x hx => by
    rw [hge ⟨x, hx⟩, hg'e (e'.toHomeomorph ⟨x, hx⟩), Homeomorph.symm_apply_apply]
  have hig' : LeftInvOn g g' T' := fun x hx => by
    rw [hg'e ⟨x, hx⟩, hge (e'.toHomeomorph.symm ⟨x, hx⟩), Homeomorph.apply_symm_apply]
  exact ⟨PLEquiv.ofInverse (joinMap f g) (joinMap f' g') (isPLOn_joinMap hf hS hg hT)
    (isPLOn_joinMap hf' (e.isCompact hS) hg' (e'.isCompact hT)) (mapsTo_joinMap hmf hmg)
    (mapsTo_joinMap hmf' hmg') (leftInvOn_joinMap hif hig) (leftInvOn_joinMap hif' hig')⟩

end General

/-! ### The coordinate model -/

section Model

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- `(u, w, t) ↦ u ⊔ w`, the linear identification of the coordinate join with `ι ⊕ κ → ℝ`. -/
def joinElim : ((ι → ℝ) × (κ → ℝ) × ℝ) →L[ℝ] (ι ⊕ κ → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => Sum.elim z.1 z.2.1
      map_add' := fun a b => by ext (i | j) <;> rfl
      map_smul' := fun c a => by ext (i | j) <;> rfl }

/-- Its inverse on the join, `w ↦ (w ∘ inl, w ∘ inr, ∑ w ∘ inr)`. -/
def joinSplit : (ι ⊕ κ → ℝ) →L[ℝ] ((ι → ℝ) × (κ → ℝ) × ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (w ∘ Sum.inl, w ∘ Sum.inr, ∑ j, w (Sum.inr j))
      map_add' := fun a b => by
        refine Prod.ext rfl (Prod.ext rfl ?_)
        simp [Finset.sum_add_distrib]
      map_smul' := fun c a => by
        refine Prod.ext rfl (Prod.ext rfl ?_)
        simp [Finset.mul_sum] }

omit [DecidableEq ι] [DecidableEq κ] in
@[simp]
theorem joinElim_apply (z : (ι → ℝ) × (κ → ℝ) × ℝ) : joinElim z = Sum.elim z.1 z.2.1 := rfl

omit [DecidableEq ι] [DecidableEq κ] in
@[simp]
theorem joinSplit_apply (w : ι ⊕ κ → ℝ) :
    joinSplit w = (w ∘ Sum.inl, w ∘ Sum.inr, ∑ j, w (Sum.inr j)) := rfl

omit [DecidableEq ι] [DecidableEq κ] in
private theorem toLeft_support (w : ι ⊕ κ → ℝ) :
    (Finset.univ.filter fun k => w k ≠ 0).toLeft =
      Finset.univ.filter fun i => w (Sum.inl i) ≠ 0 := by
  ext i
  simp

omit [DecidableEq ι] [DecidableEq κ] in
private theorem toRight_support (w : ι ⊕ κ → ℝ) :
    (Finset.univ.filter fun k => w k ≠ 0).toRight =
      Finset.univ.filter fun j => w (Sum.inr j) ≠ 0 := by
  ext j
  simp

omit [DecidableEq ι] in
private theorem support_smul (u : ι → ℝ) {c : ℝ} (hc : c ≠ 0) :
    (Finset.univ.filter fun i => (c • u) i ≠ 0) = Finset.univ.filter fun i => u i ≠ 0 := by
  ext i
  simp [hc]

omit [DecidableEq ι] in
private theorem support_nonempty {u : ι → ℝ} (hu : ∑ i, u i ≠ 0) :
    (Finset.univ.filter fun i => u i ≠ 0).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
  exact hu (Finset.sum_eq_zero fun i _ => not_not.1 (h (Finset.mem_univ i)))

/-- Normalizing a nonnegative vector supported on a face gives a point of the realization. -/
private theorem inv_smul_mem_realizedCoords {A : PreAbstractSimplicialComplex ι} {u : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hs : 0 < ∑ i, u i) (hA : (Finset.univ.filter fun i => u i ≠ 0) ∈ A) :
    (∑ i, u i)⁻¹ • u ∈ realizedCoords A := by
  rw [mem_realizedCoords_iff, support_smul u (inv_ne_zero hs.ne')]
  refine ⟨fun i => mul_nonneg (inv_nonneg.2 hs.le) (hu i), ?_, hA⟩
  simp [← Finset.mul_sum, inv_mul_cancel₀ hs.ne']

theorem realizedCoords_nonempty {A : PreAbstractSimplicialComplex ι} {v : ι}
    (hv : ({v} : Finset ι) ∈ A) : (realizedCoords A).Nonempty := by
  refine ⟨Pi.single v 1, mem_realizedCoords_iff.2 ⟨fun i => ?_, by simp, ?_⟩⟩
  · rw [Pi.single_apply]; split_ifs <;> norm_num
  · convert hv using 1
    ext i
    simp [Pi.single_apply]

/-- **The coordinate join is the realization of the abstract join.** -/
theorem nonempty_plEquiv_joinSet_realizedCoords {A : PreAbstractSimplicialComplex ι}
    {B : PreAbstractSimplicialComplex κ} (hA : (realizedCoords A).Nonempty)
    (hB : (realizedCoords B).Nonempty) :
    Nonempty (PLEquiv (joinSet (realizedCoords A) (realizedCoords B))
      (realizedCoords (A.join B))) := by
  obtain ⟨x₀, hx₀⟩ := hA
  obtain ⟨y₀, hy₀⟩ := hB
  have hmaps : MapsTo joinElim (joinSet (realizedCoords A) (realizedCoords B))
      (realizedCoords (A.join B)) := by
    rintro _ ⟨x, hx, y, hy, t, ⟨ht0, ht1⟩, rfl⟩
    obtain ⟨hx0, hx1, hxA⟩ := mem_realizedCoords_iff.1 hx
    obtain ⟨hy0, hy1, hyB⟩ := mem_realizedCoords_iff.1 hy
    have hsum : ∑ k, joinElim (joinPt x y t) k = 1 := by
      simp [joinPt, Fintype.sum_sum_type, ← Finset.mul_sum, hx1, hy1]
    refine mem_realizedCoords_iff.2 ⟨fun k => ?_, hsum, ?_⟩
    · rcases k with i | j
      · exact mul_nonneg (sub_nonneg.2 ht1) (hx0 i)
      · exact mul_nonneg ht0 (hy0 j)
    refine mem_join_iff.2 ⟨support_nonempty (by rw [hsum]; exact one_ne_zero), ?_, ?_⟩
    · rw [toLeft_support]
      rcases eq_or_ne (1 - t) 0 with h | h
      · left
        ext i
        simp [joinPt, h]
      · right
        convert hxA using 1
        ext i
        simp [joinPt, h]
    · rw [toRight_support]
      rcases eq_or_ne t 0 with h | h
      · left
        ext j
        simp [joinPt, h]
      · right
        convert hyB using 1
        ext j
        simp [joinPt, h]
  have hmaps' : MapsTo joinSplit (realizedCoords (A.join B))
      (joinSet (realizedCoords A) (realizedCoords B)) := by
    intro w hw
    obtain ⟨hw0, hw1, hwJ⟩ := mem_realizedCoords_iff.1 hw
    obtain ⟨-, hL, hR⟩ := mem_join_iff.1 hwJ
    rw [toLeft_support] at hL
    rw [toRight_support] at hR
    set a := ∑ i, w (Sum.inl i)
    set t := ∑ j, w (Sum.inr j)
    have hat : a + t = 1 := by rw [← hw1, Fintype.sum_sum_type]
    have ha0 : 0 ≤ a := Finset.sum_nonneg fun i _ => hw0 _
    have ht0 : 0 ≤ t := Finset.sum_nonneg fun j _ => hw0 _
    -- the left and right normalized points
    have hxA : 0 < a → a⁻¹ • (w ∘ Sum.inl) ∈ realizedCoords A := fun ha =>
      inv_smul_mem_realizedCoords (fun i => hw0 _) ha
        (hL.resolve_left (support_nonempty ha.ne').ne_empty)
    have hyB : 0 < t → t⁻¹ • (w ∘ Sum.inr) ∈ realizedCoords B := fun ht =>
      inv_smul_mem_realizedCoords (fun j => hw0 _) ht
        (hR.resolve_left (support_nonempty ht.ne').ne_empty)
    rcases ht0.lt_or_eq with ht | ht
    · rcases ha0.lt_or_eq with ha | ha
      · refine ⟨_, hxA ha, _, hyB ht, t, ⟨ht0, by linarith⟩, ?_⟩
        have h1t : 1 - t = a := by linarith
        show (w ∘ Sum.inl, w ∘ Sum.inr, t) = ((1 - t) • _, t • _, t)
        rw [h1t, smul_inv_smul₀ ha.ne', smul_inv_smul₀ ht.ne']
      · have hwl : w ∘ Sum.inl = 0 := funext fun i =>
          (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hw0 (Sum.inl i)).1 ha.symm i
            (Finset.mem_univ i)
        refine ⟨x₀, hx₀, _, hyB ht, t, ⟨ht0, by linarith⟩, ?_⟩
        have h1t : 1 - t = 0 := by linarith
        show (w ∘ Sum.inl, w ∘ Sum.inr, t) = ((1 - t) • _, t • _, t)
        rw [h1t, zero_smul, smul_inv_smul₀ ht.ne', hwl]
    · have hwr : w ∘ Sum.inr = 0 := funext fun j =>
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hw0 (Sum.inr j)).1 ht.symm j
          (Finset.mem_univ j)
      have ha : 0 < a := by linarith
      refine ⟨_, hxA ha, y₀, hy₀, t, ⟨ht0, by linarith⟩, ?_⟩
      have h1t : 1 - t = a := by linarith
      show (w ∘ Sum.inl, w ∘ Sum.inr, t) = ((1 - t) • _, t • _, t)
      rw [h1t, smul_inv_smul₀ ha.ne', ← ht, zero_smul, hwr]
  have hinv : LeftInvOn joinSplit joinElim (joinSet (realizedCoords A) (realizedCoords B)) := by
    rintro _ ⟨x, -, y, hy, t, -, rfl⟩
    obtain ⟨-, hy1, -⟩ := mem_realizedCoords_iff.1 hy
    simp [joinPt, ← Finset.mul_sum, hy1]
  have hinv' : LeftInvOn joinElim joinSplit (realizedCoords (A.join B)) := fun w _ => by
    simp
  exact ⟨PLEquiv.ofInverse joinElim joinSplit
    (isPLOn_continuousAffineMap joinElim.toContinuousAffineMap _)
    (isPLOn_continuousAffineMap joinSplit.toContinuousAffineMap _) hmaps hmaps' hinv hinv'⟩

end Model

/-! ### Joins of PL balls and spheres -/

section Spheres

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Joins of sets modelled on realizations of abstract complexes are modelled on the abstract
join. -/
theorem nonempty_plEquiv_join_of_models {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {A : PreAbstractSimplicialComplex ι} {B : PreAbstractSimplicialComplex κ}
    {S : Set E} {T : Set F} (hA : (realizedCoords A).Nonempty) (hB : (realizedCoords B).Nonempty)
    (φ : PLEquiv (realizedCoords A) S) (ψ : PLEquiv (realizedCoords B) T) :
    Nonempty (PLEquiv (realizedCoords (A.join B)) (joinSet S T)) := by
  obtain ⟨j⟩ := nonempty_plEquiv_joinSet_realizedCoords hA hB
  obtain ⟨k⟩ := PLEquiv.nonempty_join φ ψ (isCompactPolyhedron_realizedCoords A).isCompact
    (isCompactPolyhedron_realizedCoords B).isCompact
  exact ⟨j.symm.trans k⟩

private theorem card_univ_fin (m : ℕ) : (Finset.univ : Finset (Fin m)).card = m := by simp

private theorem singleton_mem_simplexBoundary {m : ℕ} :
    ({0} : Finset (Fin (m + 2))) ∈ simplexBoundary (Finset.univ : Finset (Fin (m + 2))) := by
  refine mem_simplexBoundary.2 ⟨Finset.singleton_nonempty _,
    Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, ?_⟩⟩
  intro h
  have := congrArg Finset.card h
  simp at this

private theorem singleton_mem_simplex {m : ℕ} :
    ({0} : Finset (Fin (m + 1))) ∈ simplex (Finset.univ : Finset (Fin (m + 1))) :=
  mem_simplex.2 ⟨Finset.singleton_nonempty _, Finset.subset_univ _⟩

omit [FiniteDimensional ℝ E] in
private theorem sphere_model {p : ℕ} {S : Set E} (hS : IsPLSphere p S) :
    Nonempty (PLEquiv
      (realizedCoords (simplexBoundary (Finset.univ : Finset (Fin (p + 2))))) S) := by
  obtain ⟨e⟩ := isPLSphere_realizedCoords_of_isCombinatorialSphere
    (isCombinatorialSphere_simplexBoundary (card_univ_fin (p + 2)))
  obtain ⟨e'⟩ := hS
  exact ⟨e.symm.trans e'⟩

omit [FiniteDimensional ℝ E] in
private theorem ball_model {p : ℕ} {S : Set E} (hS : IsPLBallE p S) :
    Nonempty (PLEquiv (realizedCoords (simplex (Finset.univ : Finset (Fin (p + 1))))) S) := by
  obtain ⟨e⟩ := isPLBall_realizedCoords_of_isCombinatorialBall
    (isCombinatorialBall_simplex (card_univ_fin (p + 1)))
  obtain ⟨e'⟩ := hS
  exact ⟨e.symm.trans e'⟩

/-- **The join of a PL `p`-sphere and a PL `q`-sphere is a PL `(p+q+1)`-sphere.** -/
theorem IsPLSphere.join {p q : ℕ} {S : Set E} {T : Set F} (hS : IsPLSphere p S)
    (hT : IsPLSphere q T) : IsPLSphere (p + q + 1) (joinSet S T) := by
  obtain ⟨φ⟩ := sphere_model hS
  obtain ⟨ψ⟩ := sphere_model hT
  obtain ⟨j⟩ := nonempty_plEquiv_join_of_models
    (realizedCoords_nonempty singleton_mem_simplexBoundary)
    (realizedCoords_nonempty singleton_mem_simplexBoundary) φ ψ
  obtain ⟨e⟩ := isPLSphere_realizedCoords_of_isCombinatorialSphere
    ((isCombinatorialSphere_simplexBoundary (card_univ_fin (p + 2))).join
      (isCombinatorialSphere_simplexBoundary (card_univ_fin (q + 2))))
  exact ⟨e.trans j⟩

/-- **The join of a PL `p`-sphere and a PL `q`-ball is a PL `(p+q+1)`-ball.** -/
theorem IsPLSphere.join_ball {p q : ℕ} {S : Set E} {T : Set F} (hS : IsPLSphere p S)
    (hT : IsPLBallE q T) : IsPLBallE (p + q + 1) (joinSet S T) := by
  obtain ⟨φ⟩ := sphere_model hS
  obtain ⟨ψ⟩ := ball_model hT
  obtain ⟨j⟩ := nonempty_plEquiv_join_of_models
    (realizedCoords_nonempty singleton_mem_simplexBoundary)
    (realizedCoords_nonempty singleton_mem_simplex) φ ψ
  obtain ⟨e⟩ := isPLBall_realizedCoords_of_isCombinatorialBall
    ((isCombinatorialSphere_simplexBoundary (card_univ_fin (p + 2))).join_ball
      (isCombinatorialBall_simplex (card_univ_fin (q + 1))))
  exact ⟨e.trans j⟩

/-- **The join of a PL `p`-ball and a PL `q`-ball is a PL `(p+q+1)`-ball.** -/
theorem IsPLBallE.join {p q : ℕ} {S : Set E} {T : Set F} (hS : IsPLBallE p S)
    (hT : IsPLBallE q T) : IsPLBallE (p + q + 1) (joinSet S T) := by
  obtain ⟨φ⟩ := ball_model hS
  obtain ⟨ψ⟩ := ball_model hT
  obtain ⟨j⟩ := nonempty_plEquiv_join_of_models (realizedCoords_nonempty singleton_mem_simplex)
    (realizedCoords_nonempty singleton_mem_simplex) φ ψ
  obtain ⟨e⟩ := isPLBall_realizedCoords_of_isCombinatorialBall
    ((isCombinatorialBall_simplex (card_univ_fin (p + 1))).join
      (isCombinatorialBall_simplex (card_univ_fin (q + 1))))
  exact ⟨e.trans j⟩

end Spheres

end TopComb
