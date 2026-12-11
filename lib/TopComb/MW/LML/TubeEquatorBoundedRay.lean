module

public import TopComb.MW.LML.TubeEquatorBounded
public import TopComb.MW.LML.TubeEquatorRay

@[expose] public section

/-! # Bounded equatorial transitions preserving the entire marked half-diameter -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML.TubeEquator

open Set Metric TauCeti UKCollar
local notation "V" => fun n : ℕ => Fin n → ℝ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {B : Set E} {n : ℕ} {U V' : Set (E × V n)}

/-- The radial segment in a cube is a compact polyhedron. -/
theorem segment_poly (u : CubeBd n) : IsCompactPolyhedron (Cube n ∩ poleRay u.val) := by
  let l := ContinuousLinearMap.toSpanSingleton ℝ u.val
  have eq : l '' Icc (0:ℝ) 1=Cube n ∩ poleRay u.val := by
    ext y
    constructor
    · rintro ⟨t,ht,rfl⟩
      refine ⟨mem_closedBall_zero_iff.2 ?_,t,ht.1,rfl⟩
      change ‖t • u.val‖ ≤ 1
      rw [norm_smul,Real.norm_of_nonneg ht.1,mem_sphere_zero_iff_norm.1 u.2,mul_one]
      exact ht.2
    · rintro ⟨hy,t,ht,rfl⟩
      have h := mem_closedBall_zero_iff.1 hy
      rw [norm_smul,Real.norm_of_nonneg ht,mem_sphere_zero_iff_norm.1 u.2,mul_one] at h
      exact ⟨t,⟨ht,h⟩,rfl⟩
  exact eq ▸ (isCompactPolyhedron_Icc (0:ℝ) 1).image (isPLOn_continuousAffineMap l.toContinuousAffineMap _)

private theorem shell_on_ray (u : V n) (dirs : ∀ i, u i=0 ∨ u i=1 ∨ u i= -1) {r t : ℝ}
    (ht : t ∈ Icc r 1) : cubeShellMap r (u,t)=t • u := by
  have a : shellPositive r t 0=0 := by simp only [shellPositive,mul_zero,zero_add,max_eq_left (sub_nonpos.2 ht.2)]
  have b : shellPositive r t 1=t := by simp only [shellPositive,mul_one,show 1+t-1=t by ring,max_eq_right ht.1]
  funext i
  change shellOdd (shellPositive r t) (u i)=t*(u i)
  rcases dirs i with h|h|h <;> rw [h] <;> norm_num [shellOdd,a,b]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Cube shell compression carries an actual coordinate half-diameter to itself. -/
theorem poleRay_supportsShell (B : Set E) (u : CubeBd n) (dirs : ∀ i, u.val i=0 ∨ u.val i=1 ∨ u.val i= -1) :
    SupportsShell B n (B ×ˢ (Cube n ∩ poleRay u.val)) := by
  intro r hr h1 z t ht h
  obtain ⟨a,ha,he⟩ := h.2.2
  have eq : cubeShellMap r (z.val.2,t) = a • u.val := he
  have at' := congrArg norm eq
  rw [norm_cubeShellMap hr ht ⟨z.val.2,z.2.2⟩,norm_smul,Real.norm_of_nonneg ha,mem_sphere_zero_iff_norm.1 u.2,mul_one] at at'
  have hθ : (z.val.2,t) = (u.val,t) := (cubeShell_inverseLaws n r hr).2.2.1.injOn
    ⟨z.2.2,ht⟩ ⟨u.2,ht⟩ (by rw [eq,shell_on_ray u.val dirs ht,at'])
  have zy := congrArg Prod.fst hθ
  refine ⟨z.2.1,mem_closedBall_zero_iff.2 ?_,r,hr.le,?_⟩
  · change ‖r • z.val.2‖ ≤ 1
    rw [norm_smul,Real.norm_of_nonneg hr.le,mem_sphere_zero_iff_norm.1 z.2.2,mul_one]
    exact h1.le
  · exact congrArg (r • ·) zy

/-- Replace a coordinate change on a true two-sided neighborhood of the equator
by a compact automorphism with exactly its original values near the equator and
with the marked coordinate half-diameter fixed all the way to its endpoint. -/
theorem exists_bounded_poleRay_blocks (hB : IsCompactPolyhedron B) (hU : IsCompactPolyhedron U)
    (us : U ⊆ B ×ˢ Cube n) (vs : V' ⊆ B ×ˢ Cube n) (g : PLEquiv U V')
    {σ : ℝ} (hσ : 0<σ) (margin : normalDisk B n σ ⊆ U ∩ V') (u : CubeBd n)
    (dirs : ∀ i, u.val i=0 ∨ u.val i=1 ∨ u.val i= -1)
    (trace : ∀ z : U, (g.toHomeomorph z).val.2 ∈ poleRay u.val ↔ z.val.2 ∈ poleRay u.val)
    (fix : ∀ z : U, z.val.2 ∈ poleRay u.val → (g.toHomeomorph z).val=z.val)
    {ι : Type} [Finite ι] (K : ι → Set E) (hK : ∀ i, IsCompactPolyhedron (K i)) (ks : ∀ i, K i ⊆ B)
    (gm : ∀ i, g.MapsPair (K i ×ˢ Cube n) (K i ×ˢ Cube n)) :
    ∃ (F : PLEquiv (B ×ˢ Cube n) (B ×ˢ Cube n)) (r : ℝ), 0<r ∧ r<1 ∧
      ∃ sub : normalDisk B n r ⊆ U,
        (∀ z : normalDisk B n r, (F.toHomeomorph ⟨z.val,us (sub z.2)⟩).val=(g.toHomeomorph ⟨z.val,sub z.2⟩).val) ∧
        (∀ z : B ×ˢ Cube n, z.val.2 ∈ poleRay u.val → F.toHomeomorph z=z) ∧
        ∀ i, F.MapsPair (K i ×ˢ Cube n) (K i ×ˢ Cube n) := by
  let A := B ×ˢ (Cube n ∩ poleRay u.val)
  have mem (x : E × V n) (hx : x ∈ B ×ˢ Cube n) : x ∈ A ↔ x.2 ∈ poleRay u.val :=
    ⟨fun h => h.2.2,fun h => ⟨hx.1,hx.2,h⟩⟩
  have za : B ×ˢ {(0 : V n)} ⊆ A := by
    rintro ⟨x,w⟩ ⟨hx,hw⟩
    rw [show w=0 from hw]
    exact ⟨hx,mem_closedBall_self zero_le_one,0,le_rfl,(zero_smul _ _).symm⟩
  have ga : g.MapsPair A A := fun z => (mem _ (vs (g.toHomeomorph z).2)).trans ((trace z).trans (mem _ (us z.2)).symm)
  obtain ⟨F,r,hr,h1,sub,agree,mark,blocks⟩ := exists_bounded_germ hB hU us vs g hσ margin
    (isCompactPolyhedron_prod hB (segment_poly u)) (Set.prod_mono_right inter_subset_left) za ga (fun x hx => fix x hx.2.2)
    (poleRay_supportsShell B u dirs) K hK ks gm
  exact ⟨F,r,hr,h1,sub,agree,fun z h => mark z ((mem _ z.2).2 h),blocks⟩

/-- A bounded realization preserving a coordinate half-diameter. -/
theorem exists_bounded_poleRay (hB : IsCompactPolyhedron B) (hU : IsCompactPolyhedron U)
    (us : U ⊆ B ×ˢ Cube n) (vs : V' ⊆ B ×ˢ Cube n) (g : PLEquiv U V')
    {σ : ℝ} (hσ : 0<σ) (margin : normalDisk B n σ ⊆ U ∩ V') (u : CubeBd n)
    (dirs : ∀ i, u.val i=0 ∨ u.val i=1 ∨ u.val i= -1)
    (trace : ∀ z : U, (g.toHomeomorph z).val.2 ∈ poleRay u.val ↔ z.val.2 ∈ poleRay u.val)
    (fix : ∀ z : U, z.val.2 ∈ poleRay u.val → (g.toHomeomorph z).val=z.val) :
    ∃ (F : PLEquiv (B ×ˢ Cube n) (B ×ˢ Cube n)) (r : ℝ), 0<r ∧ r<1 ∧
      ∃ sub : normalDisk B n r ⊆ U,
        (∀ z : normalDisk B n r, (F.toHomeomorph ⟨z.val,us (sub z.2)⟩).val=(g.toHomeomorph ⟨z.val,sub z.2⟩).val) ∧
        ∀ z : B ×ˢ Cube n, z.val.2 ∈ poleRay u.val → F.toHomeomorph z=z := by
  obtain ⟨F,r,hr,h1,sub,agree,ray,_⟩ := exists_bounded_poleRay_blocks hB hU us vs g hσ margin u dirs trace fix
    (fun i : Empty => i.elim) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
  exact ⟨F,r,hr,h1,sub,agree,ray⟩

/-- In the coordinates used by the continued annulus, the positive ray is the
last basis vector. The original coordinate change and its inverse need only
fix the marked points in their respective domains. -/
theorem exists_bounded_northRay {p : ℕ} {U V' : Set (E × V (p+1))}
    (hB : IsCompactPolyhedron B) (hU : IsCompactPolyhedron U)
    (us : U ⊆ B ×ˢ Cube (p+1)) (vs : V' ⊆ B ×ˢ Cube (p+1)) (g : PLEquiv U V')
    {σ : ℝ} (hσ : 0<σ) (margin : normalDisk B (p+1) σ ⊆ U ∩ V')
    (fwd : ∀ z : U, z.val.2 ∈ poleRay (northPole p) → (g.toHomeomorph z).val=z.val)
    (rev : ∀ z : V', z.val.2 ∈ poleRay (northPole p) → (g.toHomeomorph.symm z).val=z.val) :
    ∃ (F : PLEquiv (B ×ˢ Cube (p+1)) (B ×ˢ Cube (p+1))) (r : ℝ), 0<r ∧ r<1 ∧
      ∃ sub : normalDisk B (p+1) r ⊆ U,
        (∀ z : normalDisk B (p+1) r, (F.toHomeomorph ⟨z.val,us (sub z.2)⟩).val=(g.toHomeomorph ⟨z.val,sub z.2⟩).val) ∧
        ∀ z : B ×ˢ Cube (p+1), z.val.2 ∈ poleRay (northPole p) → F.toHomeomorph z=z := by
  have hp : northPole p ∈ CubeBd (p+1) := mem_sphere_iff_exists.2
    ⟨mem_closedBall_iff_abs.1 (snoc_mem_cube.2 ⟨mem_closedBall_self zero_le_one,by norm_num⟩),
      Fin.last _,by rw [northPole,Fin.snoc_last,abs_one]⟩
  have dirs (i : Fin (p+1)) : northPole p i=0 ∨ northPole p i=1 ∨ northPole p i= -1 := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact Or.inr (Or.inl (Fin.snoc_last ..))
    · exact Or.inl (Fin.snoc_castSucc ..)
  apply exists_bounded_poleRay hB hU us vs g hσ margin ⟨northPole p,hp⟩ dirs _ fwd
  intro z
  constructor
  · intro h
    have eq := rev (g.toHomeomorph z) h
    rw [Homeomorph.symm_apply_apply] at eq
    exact (congrArg Prod.snd eq).symm ▸ h
  · intro h
    rw [fwd z h];exact h

end TopComb.MW.LinearFrame.LML.TubeEquator
