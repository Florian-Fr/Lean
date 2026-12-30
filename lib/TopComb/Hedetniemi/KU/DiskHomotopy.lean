module

public import TopComb.Hedetniemi.KU.PoweredTest

/-!
# Disk models, descended homotopies and radial extensions

The product of the disk model with a compact space is a quotient of the product of disks, so
homotopies defined on the disk model descend (`homotopic_of_diskHomotopy`). Radial extension of
maps between unit spheres and the uniqueness of odd maps from a sphere up to equivariant homotopy
in the relevant dimension (`oddSphere_homotopy`).
-/

@[expose] public section

noncomputable section
open scoped unitInterval

noncomputable section
namespace TopComb.Hedetniemi.KU
open KTheory Metric Set Topology
open scoped unitInterval

section DiskProduct
variable (B : Type) [TopologicalSpace B]

/-- The product `B × Dⁿ` of `B` with `n` closed unit disks. -/
@[reducible] def DiskProduct : ℕ → Type
  | 0 => B
  | n+1 => DiskProduct n × CDisk

@[reducible] instance instDiskProductTop : ∀ n, TopologicalSpace (DiskProduct B n)
  | 0 => inferInstanceAs (TopologicalSpace B)
  | n+1 => @instTopologicalSpaceProd _ _ (instDiskProductTop n) inferInstance

instance instDiskProductCompact [CompactSpace B] : ∀ n, CompactSpace (DiskProduct B n)
  | 0 => inferInstanceAs (CompactSpace B)
  | n+1 => by
    change CompactSpace (DiskProduct B n × CDisk)
    let := instDiskProductCompact n
    infer_instance

instance instDiskProductT2 [T2Space B] : ∀ n, T2Space (DiskProduct B n)
  | 0 => inferInstanceAs (T2Space B)
  | n+1 => by
    change T2Space (DiskProduct B n × CDisk)
    let := instDiskProductT2 n
    infer_instance

instance instDiskProductNonempty [Nonempty B] : ∀ n, Nonempty (DiskProduct B n)
  | 0 => inferInstanceAs (Nonempty B)
  | n+1 => by
    let := instDiskProductNonempty n
    exact ⟨(Classical.arbitrary (DiskProduct B n),⟨0,mem_closedBall_zero_iff.mpr (by simp)⟩)⟩

/-- The product of the collapse maps `D → ℂP¹`, from `B × Dⁿ` to `B × (ℂP¹)ⁿ`. -/
def diskQuot : (n : ℕ) → C(DiskProduct B n,CPProduct B n)
  | 0 => ContinuousMap.id B
  | n+1 => (diskQuot n).prodMap cpDisk

/-- The points of `B × Dⁿ` with some disk coordinate on the boundary circle. -/
def diskBound : (n : ℕ) → Set (DiskProduct B n)
  | 0 => ∅
  | n+1 => {p | p.1 ∈ diskBound n ∨ ‖p.2.val‖=1}

theorem diskQuot_surj (n : ℕ) : Function.Surjective (diskQuot B n) := by
  induction n with
  | zero => exact Function.surjective_id
  | succ n ih =>
    rintro ⟨x,y⟩
    obtain ⟨u,hu⟩ := ih x
    obtain ⟨v,hv⟩ := cpDisk_surjective y
    exact ⟨(u,v),Prod.ext hu hv⟩

theorem diskQuot_fiber (n : ℕ) (x y : DiskProduct B n) (h : diskQuot B n x = diskQuot B n y) :
    x=y ∨ x∈diskBound B n ∧ y∈diskBound B n := by
  induction n with
  | zero => exact Or.inl h
  | succ n ih =>
    obtain ⟨u,z⟩ := x
    obtain ⟨v,w⟩ := y
    have h1 : diskQuot B n u = diskQuot B n v := congrArg Prod.fst h
    have h2 : cpDisk z = cpDisk w := congrArg Prod.snd h
    rcases ih u v h1 with rfl | hu
    · rcases cpDisk_fiber h2 with rfl|hz
      · exact Or.inl rfl
      · exact Or.inr ⟨Or.inr hz.1,Or.inr hz.2⟩
    · exact Or.inr ⟨Or.inl hu.1,Or.inl hu.2⟩

theorem diskQuot_quotient [CompactSpace B] [T2Space B] (n : ℕ) :
    IsQuotientMap (diskQuot B n) :=
  (diskQuot B n).continuous.isClosedMap.isQuotientMap (diskQuot B n).continuous (diskQuot_surj B n)

/-- The projection from `B × Dⁿ` to `B`. -/
def diskBase : (n : ℕ) → C(DiskProduct B n,B)
  | 0 => ContinuousMap.id B
  | n+1 => (diskBase n).comp ContinuousMap.fst

/-- The coordinate projections from `B × Dⁿ` to the disk. -/
def diskCoord : (n : ℕ) → Fin n → C(DiskProduct B n,CDisk)
  | 0 => fun i => Fin.elim0 i
  | n+1 => fun i => Fin.lastCases ContinuousMap.snd
    (fun j => (diskCoord n j).comp ContinuousMap.fst) i

theorem diskBound_iff (n : ℕ) (x : DiskProduct B n) :
    x∈diskBound B n ↔ ∃ i:Fin n, ‖(diskCoord B n i x).val‖=1 := by
  induction n with
  | zero => simp [diskBound]
  | succ n ih =>
    obtain ⟨u,z⟩ := x
    change u∈diskBound B n ∨ ‖z.val‖=1 ↔ _
    rw [ih u]
    constructor
    · rintro (⟨i,hi⟩|hz)
      · refine ⟨i.castSucc,?_⟩
        simpa [diskCoord] using hi
      · refine ⟨Fin.last n,?_⟩
        simpa [diskCoord] using hz
    · rintro ⟨i,hi⟩
      induction i using Fin.lastCases with
      | last => exact Or.inr (by simpa [diskCoord] using hi)
      | cast i => exact Or.inl ⟨i,by simpa [diskCoord] using hi⟩

theorem cpBase_diskQuot (n : ℕ) (x : DiskProduct B n) :
    cpBase B n (diskQuot B n x) = diskBase B n x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih x.1

theorem cpCoord_diskQuot (n : ℕ) (i : Fin n) (x : DiskProduct B n) :
    cpCoord B n i (diskQuot B n x) = cpDisk (diskCoord B n i x) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.lastCases with
    | last => simp [cpCoord,diskCoord,diskQuot]
    | cast i => simpa [cpCoord,diskCoord,diskQuot] using ih i x.1

end DiskProduct

section DiskHomotopy
variable {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B] {N : ℕ}
variable (P : Proj B N) (hP : P.IsLine) (m k : ℕ)

/-- The product of `diskQuot` with the identity of the unit interval. -/
def diskHomotopyQuotMap : C(I×DiskProduct B m,I×CPProduct B m) :=
  (ContinuousMap.id I).prodMap (diskQuot B m)

omit [CompactSpace B] [T2Space B] in
theorem diskHomotopyQuotMap_surj : Function.Surjective (diskHomotopyQuotMap (B:=B) m) := by
  rintro ⟨t,x⟩
  obtain ⟨u,hu⟩ := diskQuot_surj B m x
  exact ⟨(t,u),Prod.ext rfl hu⟩

theorem diskHomotopyQuotMap_quotient : IsQuotientMap (diskHomotopyQuotMap (B:=B) m) :=
  (diskHomotopyQuotMap m).continuous.isClosedMap.isQuotientMap
    (diskHomotopyQuotMap m).continuous (diskHomotopyQuotMap_surj m)

omit [CompactSpace B] [T2Space B] in
theorem diskHomotopy_factors (H : C(I×DiskProduct B m,ProductComp P m k))
    (hH : ∀ t x, x∈diskBound B m → H (t,x) ∈ fat P hP m k) :
    Function.FactorsThrough ((collapse P hP m k).comp H) (diskHomotopyQuotMap (B:=B) m) := by
  intro a b h
  have ht : a.1=b.1 := congrArg (Prod.fst : I×CPProduct B m→I) h
  have hx : diskQuot B m a.2=diskQuot B m b.2 :=
      congrArg (Prod.snd : I×CPProduct B m→CPProduct B m) h
  rcases diskQuot_fiber B m a.2 b.2 hx with h'|h'
  · have he : a=b := Prod.ext ht h'
    rw [he]
  · exact collapse_fat P hP m k _ _ (hH _ _ h'.1) (hH _ _ h'.2)

/-- A homotopy of the explicit compactified products which carries the disk boundary
into the collapsed fat set factors through the iterated compactification of the disks. -/
def descendDiskHomotopy (H : C(I×DiskProduct B m,ProductComp P m k))
    (hH : ∀ t x, x∈diskBound B m → H (t,x) ∈ fat P hP m k) :
    C(I×CPProduct B m,SmashComp P hP m k) :=
  (diskHomotopyQuotMap_quotient m).lift ((collapse P hP m k).comp H)
    (diskHomotopy_factors P hP m k H hH)

theorem descendDiskHomotopy_spec (H : C(I×DiskProduct B m,ProductComp P m k))
    (hH : ∀ t x, x∈diskBound B m → H (t,x) ∈ fat P hP m k)
    (t : I) (x : DiskProduct B m) :
    descendDiskHomotopy P hP m k H hH (t,diskQuot B m x) = collapse P hP m k (H (t,x)) := by
  unfold descendDiskHomotopy
  exact DFunLike.congr_fun ((diskHomotopyQuotMap_quotient m).lift_comp ((collapse P hP m k).comp H)
      (diskHomotopy_factors P hP m k H hH)) (t,x)

/-- Actual endpoint maps connected by a disk homotopy preserving the collapsed boundary
are homotopic. -/
theorem homotopic_of_diskHomotopy (F G : C(CPProduct B m,SmashComp P hP m k))
    (H : C(I×DiskProduct B m,ProductComp P m k))
    (hH : ∀ t x, x∈diskBound B m → H (t,x)∈fat P hP m k)
    (h0 : ∀ x, collapse P hP m k (H (0,x)) = F (diskQuot B m x))
    (h1 : ∀ x, collapse P hP m k (H (1,x)) = G (diskQuot B m x)) :
    F.Homotopic G := by
  refine ⟨⟨descendDiskHomotopy P hP m k H hH,?_,?_⟩⟩
  · intro x
    obtain ⟨u,rfl⟩ := diskQuot_surj B m x
    exact (descendDiskHomotopy_spec P hP m k H hH 0 u).trans (h0 u)
  · intro x
    obtain ⟨u,rfl⟩ := diskQuot_surj B m x
    exact (descendDiskHomotopy_spec P hP m k H hH 1 u).trans (h1 u)

end DiskHomotopy
end TopComb.Hedetniemi.KU

noncomputable section
open Set Metric Topology Filter
open scoped unitInterval
namespace TopComb.Hedetniemi

variable {B V W : Type} [TopologicalSpace B]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The unit sphere of a seminormed group. -/
abbrev UnitSphere (V : Type) [SeminormedAddCommGroup V] := sphere (0:V) 1

/-- The normalization of a nonzero vector as a point of the unit sphere. -/
def normalized (v : V) (hv : v≠0) : UnitSphere V :=
  ⟨NormedSpace.normalize v,mem_sphere_zero_iff_norm.mpr
      (NormedSpace.norm_normalize_eq_one_iff.mpr hv)⟩

/-- The radial extension `v ↦ ‖v‖ f (v / ‖v‖)` of a family of maps between unit spheres. -/
def radial (f : C(B×UnitSphere V,UnitSphere W)) (p : B×V) : W := by
  classical
  exact if h : p.2=0 then 0 else ‖p.2‖ • (f (p.1,normalized p.2 h)).val

theorem radial_norm (f : C(B×UnitSphere V,UnitSphere W)) (p : B×V) :
    ‖radial f p‖=‖p.2‖ := by
  by_cases h:p.2=0
  · simp [radial,h]
  · simp [radial,h,norm_smul,norm_eq_of_mem_sphere]

theorem radial_continuous (f : C(B×UnitSphere V,UnitSphere W)) : Continuous (radial f) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p.2=0
  · rw [ContinuousAt]
    have hZ : radial f p=0 := by simp [radial,hp]
    rw [hZ]
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    have h : (fun q => ‖radial f q‖) = (fun q : B×V => ‖q.2‖) := funext (radial_norm f)
    rw [h,← show ‖p.2‖=0 by simp [hp]]
    exact (continuous_snd.norm).continuousAt
  · let U : Set (B×V) := {q | q.2≠0}
    have hU : IsOpen U := isOpen_ne_fun continuous_snd continuous_const
    have hpU : p∈U := hp
    have hC : Continuous (fun q : U => radial f q.val) := by
      let S : C(U,UnitSphere V) :=
        ⟨fun q => normalized q.val.2 q.property,by
          apply Continuous.subtype_mk
          unfold NormedSpace.normalize
          exact (((continuous_snd.comp continuous_subtype_val).norm).inv₀
            (fun q => norm_ne_zero_iff.mpr q.property)).smul
                (continuous_snd.comp continuous_subtype_val)⟩
      have hEq : (fun q : U => radial f q.val) =
          (fun q : U => ‖q.val.2‖ • (f (q.val.1,S q)).val) := by
        funext q
        have hq : q.val.2≠0 := q.property
        rw [radial,dite_eq_right hq]
        rfl
      rw [hEq]
      exact ((continuous_snd.comp continuous_subtype_val).norm).smul
        (continuous_subtype_val.comp (f.continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk S.continuous)))
    exact ((continuousOn_iff_continuous_domRestrict.2 hC) p hpU).continuousAt (hU.mem_nhds hpU)

theorem radial_sphere (f : C(B×UnitSphere V,UnitSphere W)) (p : B) (x : UnitSphere V) :
    radial f (p,x.val) = (f (p,x)).val := by
  have hn : x.val≠0 := by intro h; have :=
      norm_eq_of_mem_sphere x; rw [h,norm_zero] at this; norm_num at this
  have he : normalized x.val hn=x := by
    apply Subtype.ext
    simp [normalized,NormedSpace.normalize,norm_eq_of_mem_sphere x]
  rw [radial,dite_eq_right hn,norm_eq_of_mem_sphere x,one_smul,he]

/-- The antipodal map of the unit sphere. -/
def sphereNeg (x : UnitSphere V) : UnitSphere V :=
    ⟨-x.val,by rw [mem_sphere_zero_iff_norm,norm_neg,norm_eq_of_mem_sphere x]⟩

theorem radial_equivariant (f : C(B×UnitSphere V,UnitSphere W)) (τ : B→B)
    (h : ∀ p v, (f (τ p,sphereNeg v)).val = -(f (p,v)).val) (p:B) (v:V) :
    radial f (τ p,-v) = -radial f (p,v) := by
  by_cases hv:v=0
  · simp [radial,hv]
  have hnv : -v≠0 := neg_ne_zero.mpr hv
  have he : normalized (-v) hnv = sphereNeg (normalized v hv) := by
    apply Subtype.ext
    simp [normalized,sphereNeg,NormedSpace.normalize,norm_neg]
  rw [radial,dite_eq_right hnv,radial,dite_eq_right hv,he,norm_neg,h]
  simp

theorem radial_pos_smul (f : C(B×UnitSphere V,UnitSphere W)) (p : B) (v : V)
    (r : ℝ) (hr : 0≤r) : radial f (p,r•v) = r • radial f (p,v) := by
  by_cases hv:v=0
  · simp [hv,radial]
  by_cases hr0:r=0
  · simp [hr0,radial]
  have hrv : r•v≠0 := smul_ne_zero hr0 hv
  have he : normalized (r•v) hrv = normalized v hv := by
    apply Subtype.ext
    change NormedSpace.normalize (r•v) = NormedSpace.normalize v
    unfold NormedSpace.normalize
    rw [norm_smul,Real.norm_of_nonneg hr,smul_smul]
    congr 1
    field_simp [hr0]
  rw [radial,dite_eq_right hrv,radial,dite_eq_right hv,he,norm_smul,Real.norm_of_nonneg
      hr,smul_smul]

section Unique
variable {n : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
/-- The Euclidean space `ℝⁿ⁺¹`. -/
abbrev EReal (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))

theorem oddSphere_homotopy (hdim : n+1 < Module.finrank ℝ Y)
    (f g : C(UnitSphere (EReal n),UnitSphere Y))
    (hf : ∀ x, (f (sphereNeg x)).val = -(f x).val)
    (hg : ∀ x, (g (sphereNeg x)).val = -(g x).val) :
    ∃ H : C(I×UnitSphere (EReal n),UnitSphere Y),
      (∀ t x, (H (t,sphereNeg x)).val = -(H (t,x)).val) ∧
      (∀ x,H (0,x)=f x) ∧ (∀ x,H (1,x)=g x) := by
  let fa : C(Unit×UnitSphere (EReal n),UnitSphere Y) := f.comp ContinuousMap.snd
  let ga : C(Unit×UnitSphere (EReal n),UnitSphere Y) := g.comp ContinuousMap.snd
  let F : EReal n→Y := fun x => radial fa ((),x)
  let G : EReal n→Y := fun x => radial ga ((),x)
  have hF : Continuous F := (radial_continuous fa).comp (continuous_const.prodMk continuous_id)
  have hG : Continuous G := (radial_continuous ga).comp (continuous_const.prodMk continuous_id)
  have heF : ∀ x,F (-x) = -F x := by
    intro x
    exact radial_equivariant fa id (fun _ v => hf v) () x
  have heG : ∀ x,G (-x) = -G x := by
    intro x
    exact radial_equivariant ga id (fun _ v => hg v) () x
  have hnF : ∀ x∈sphere (0:EReal n) 1,F x≠0 := by
    intro x hx h
    have hh := radial_norm fa ((),x)
    change ‖F x‖=‖x‖ at hh
    rw [h,norm_zero,mem_sphere_zero_iff_norm.mp hx] at hh
    norm_num at hh
  have hnG : ∀ x∈sphere (0:EReal n) 1,G x≠0 := by
    intro x hx h
    have hh := radial_norm ga ((),x)
    change ‖G x‖=‖x‖ at hh
    rw [h,norm_zero,mem_sphere_zero_iff_norm.mp hx] at hh
    norm_num at hh
  obtain ⟨H,hHc,hHe,hH0,hH1,hHn⟩ :=
    TopComb.AntipodalHomotopy.exists_nonzero_homotopy
      (-ContinuousLinearMap.id ℝ Y) (by intro x; simp) hdim hF hG heF heG hnF hnG
  let R : C(I×UnitSphere (EReal n),Y) :=
    ⟨fun p => H (p.1.val,p.2.val),hHc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))⟩
  have hRn (p : I×UnitSphere (EReal n)) : R p≠0 := hHn _ p.1.property _ p.2.property
  let S : C(I×UnitSphere (EReal n),UnitSphere Y) :=
    ⟨fun p => normalized (R p) (hRn p),by
      apply Continuous.subtype_mk
      unfold NormedSpace.normalize
      exact (R.continuous.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (hRn p))).smul R.continuous⟩
  refine ⟨S,?_,?_,?_⟩
  · intro t x
    change NormedSpace.normalize (H (t.val,-x.val)) = -NormedSpace.normalize (H (t.val,x.val))
    rw [hHe]
    simp [NormedSpace.normalize]
  · intro x
    apply Subtype.ext
    change NormedSpace.normalize (H (0,x.val)) = (f x).val
    rw [hH0]
    change NormedSpace.normalize (radial fa ((),x.val)) = _
    rw [radial_sphere]
    change NormedSpace.normalize (f x).val = _
    simp [NormedSpace.normalize,norm_eq_of_mem_sphere]
  · intro x
    apply Subtype.ext
    change NormedSpace.normalize (H (1,x.val)) = (g x).val
    rw [hH1]
    change NormedSpace.normalize (radial ga ((),x.val)) = _
    rw [radial_sphere]
    change NormedSpace.normalize (g x).val = _
    simp [NormedSpace.normalize,norm_eq_of_mem_sphere]
end Unique

section Rescale
variable {B V W : Type} [TopologicalSpace B]
variable [NormedAddCommGroup V]
variable [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The map `p ↦ ‖p.2‖ • (f p / ‖f p‖)` rescaling `f` to the norm of the second coordinate. -/
def normMatch (f : C(B×V,W)) (p : B×V) : W := ‖p.2‖ • NormedSpace.normalize (f p)

theorem normMatch_norm (f : C(B×V,W)) (h : ∀ p,f p=0↔p.2=0) (p : B×V) :
    ‖normMatch f p‖ = ‖p.2‖ := by
  by_cases hp:p.2=0
  · simp [normMatch,hp]
  · rw [normMatch,norm_smul,Real.norm_of_nonneg (norm_nonneg _),
      NormedSpace.norm_normalize_eq_one_iff.mpr (fun he=>hp ((h p).mp he)),mul_one]

theorem normMatch_cont (f : C(B×V,W)) (h : ∀ p,f p=0↔p.2=0) :
    Continuous (normMatch f) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp:p.2=0
  · have hZ : normMatch f p=0 := by simp [normMatch,hp]
    rw [ContinuousAt,hZ]
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero,normMatch_norm f h]
    rw [← show ‖p.2‖=0 by simp [hp]]
    exact continuous_snd.norm.continuousAt
  · unfold normMatch NormedSpace.normalize
    apply ContinuousAt.smul continuous_snd.norm.continuousAt
    exact (f.continuous.continuousAt.norm.inv₀
        (norm_ne_zero_iff.mpr (fun he=>hp ((h p).mp he)))).smul
      f.continuous.continuousAt

theorem normMatch_eq (f : C(B×V,W)) (p : B×V) (h : ‖f p‖=‖p.2‖) :
    normMatch f p=f p := by
  by_cases hp:p.2=0
  · have hf : f p=0 := norm_eq_zero.mp (h.trans (by simp [hp]))
    simp [normMatch,hp,hf]
  · unfold normMatch NormedSpace.normalize
    rw [smul_smul,← h,mul_inv_cancel₀
        (norm_ne_zero_iff.mpr
            (fun he=>hp (norm_eq_zero.mp (h.symm.trans (by simp [he]))))),one_smul]

end Rescale
end TopComb.Hedetniemi
