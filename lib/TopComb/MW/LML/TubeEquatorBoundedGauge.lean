module

public import TopComb.MW.LML.TubeEquatorBoundedShell
public import TopComb.Unknot.LMLHudsonGauge

@[expose] public section

/-! # A uniform small disk for a PL change of product coordinates -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML.TubeEquator

open Set Metric Filter Topology TauCeti UKCollar
local notation "V" => fun n : ℕ => Fin n → ℝ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {B : Set E} {n : ℕ} {U V' A : Set (E × V n)}

/-- Relative normalization of a PL germ carrying one closed coordinate neighborhood
to another. An ambient equivalence makes it an exact self-map of a uniform normal
disk; it is fixed on the chosen marked set and can preserve any finite collection
of base blocks. -/
theorem exists_normalized_germ (hB : IsCompactPolyhedron B) (hU : IsCompactPolyhedron U)
    (us : U ⊆ B ×ˢ Cube n) (vs : V' ⊆ B ×ˢ Cube n) (g : PLEquiv U V')
    {σ : ℝ} (hσ : 0<σ) (margin : normalDisk B n σ ⊆ U ∩ V') (hA : IsCompactPolyhedron A)
    (asub : A ⊆ B ×ˢ Cube n) (za : B ×ˢ {(0 : V n)} ⊆ A)
    (ga : g.MapsPair A A) (fix : ∀ z : U, z.val ∈ A → (g.toHomeomorph z).val=z.val)
    {ι : Type} [Finite ι] (K : ι → Set E) (hK : ∀ i, IsCompactPolyhedron (K i)) (ks : ∀ i, K i ⊆ B) :
    ∃ r : ℝ, 0<r ∧ r<1 ∧ ∃ (sub : normalDisk B n r ⊆ U)
      (φ : PLEquiv (B ×ˢ Cube n) (B ×ˢ Cube n)) (f : PLEquiv (normalDisk B n r) (normalDisk B n r)),
      (∀ z : B ×ˢ Cube n, z.val ∈ A → φ.toHomeomorph z=z) ∧
      (∀ i, φ.MapsPair (K i ×ˢ Cube n) (K i ×ˢ Cube n)) ∧
      f.MapsPair (normalSphere B n r) (normalSphere B n r) ∧ ∀ z : normalDisk B n r,
        (f.toHomeomorph z).val = (φ.toHomeomorph ⟨(g.toHomeomorph ⟨z.val,sub z.2⟩).val,vs (g.toHomeomorph _).2⟩).val := by
  classical
  let P := B ×ˢ Cube n
  let Z := B ×ˢ {(0 : V n)}
  let normN (z : E × V n) := ‖z.2‖
  have hP : IsCompactPolyhedron P := isCompactPolyhedron_prod hB (isCell_closedBall _).isCompactPolyhedron
  have hZ : IsCompactPolyhedron Z := isCompactPolyhedron_prod hB (isPLBall_singleton (0:V n)).isCompactPolyhedron'
  have zp : Z ⊆ P := za.trans asub
  have np (T : Set (E × V n)) : TauCeti.IsPLOn normN T := (isPLOn_norm univ).comp
    (isPLOn_continuousAffineMap (ContinuousLinearMap.snd ℝ E (V n)).toContinuousAffineMap _) (mapsTo_univ _ _)
  have nzero (z : P) : normN z.val=0 ↔ z.val ∈ Z := (norm_eq_zero (E:=V n)).trans (and_iff_right z.2.1).symm
  obtain ⟨u,v,hu,hv,um,vm,vu,uv,ue,ve⟩ := UKCollar.exists_maps' g
  have preZ (z : V') : normN (v z.val)=0 ↔ z.val ∈ Z := by
    let x := g.toHomeomorph.symm z
    have vx : v z.val=x.val := ve _ z.2
    have eq : g.toHomeomorph x=z := g.toHomeomorph.apply_symm_apply _
    rw [vx]
    constructor
    · intro h
      have xz := (nzero ⟨x.val,us x.2⟩).1 h
      exact (congrArg Subtype.val eq ▸ fix x (za xz)) ▸ xz
    · intro hz
      have xA : x.val ∈ A := (ga x).1 (eq.symm ▸ za hz)
      have hx : x.val=z.val := (fix x xA).symm.trans (congrArg Subtype.val eq)
      exact (nzero ⟨x.val,us x.2⟩).2 (hx.symm ▸ hz)
  have vnh : IsNbhdFn V' Z (normN ∘ v) := ⟨(np U).comp hv vm,fun _ _ => norm_nonneg _,fun a ha => preZ ⟨a,ha⟩⟩
  have anh : IsNbhdFn A Z normN := ⟨np _,fun _ _ => norm_nonneg _,fun z hz => nzero ⟨z,asub hz⟩⟩
  have agree : EqOn (normN ∘ v) normN (V' ∩ A) := by
    intro z hz
    let y : V' := ⟨z,hz.1⟩
    let x := g.toHomeomorph.symm y
    have eq : g.toHomeomorph x=y := g.toHomeomorph.apply_symm_apply _
    have hx := fix x ((ga x).1 (eq.symm ▸ hz.2))
    exact congrArg normN ((ve z hz.1).trans (hx.symm.trans (congrArg Subtype.val eq)))
  obtain ⟨θ,hθ,θV,θA⟩ := TopComb.MW.LML.exists_relative_nbhdFn_two hP hZ (g.isCompactPolyhedron hU) hA zp vs asub vnh anh agree
  have θg (x) (hx : x ∈ U) : θ (u x)=normN x := (θV (um hx)).trans (congrArg normN (vu x hx))
  have sm := eventually_sublevel_subset hP.isCompact hθ.1.continuousOn hθ.2.1
    ((isOpen_lt (continuous_norm.comp continuous_snd) continuous_const) : IsOpen {z : E × V n | ‖z.2‖ < σ})
    (fun z hz h => by change ‖z.2‖ < σ;rw [show z.2=0 from ((hθ.2.2 z hz).1 h).2,norm_zero];exact hσ)
  have cmp := eventually_exists_sublevel_equiv_fix_agree hP hθ.1 (np _) hθ.2.1
    (fun _ _ => norm_nonneg _) (fun z hz => (hθ.2.2 z hz).trans (nzero ⟨z,hz⟩).symm)
    (fun i : ι => (show IsCompactPolyhedron (K i ×ˢ Cube n) from isCompactPolyhedron_prod (hK i) (isCell_closedBall _).isCompactPolyhedron))
    (fun i => Set.prod_mono_left (ks i)) hA asub θA
  obtain ⟨r,⟨⟨a,b,ha,hb,ma,mb,ba,ab,lev,mk,fa⟩,small⟩,hr⟩ := (((cmp.and sm).and (Ioo_mem_nhdsGT (lt_min hσ zero_lt_one)))).exists
  have h1 : r<1 := hr.2.trans_le (min_le_right _ _)
  let D := normalDisk B n r
  have du : D ⊆ U := fun z hz => (margin ⟨hz.1,closedBall_subset_closedBall (hr.2.le.trans (min_le_left _ _)) hz.2⟩).1
  have dp : D ⊆ P := Set.prod_mono_right (closedBall_subset_closedBall h1.le)
  have bv : MapsTo b D V' := by
    intro z hz
    have bzp := mb (dp hz)
    have eq := (lev _ bzp).1
    rw [ab (dp hz)] at eq
    have near := small ⟨bzp,eq.2 (mem_closedBall_zero_iff.1 hz.2)⟩
    exact (margin ⟨bzp.1,mem_closedBall_zero_iff.2 near.le⟩).2
  have uf : MapsTo (a ∘ u) D D := by
    intro z hz
    have hv' := vs (um (du hz))
    exact ⟨(ma hv').1,mem_closedBall_zero_iff.2 ((lev _ hv').1.1 ((θg _ (du hz)).symm ▸ mem_closedBall_zero_iff.1 hz.2))⟩
  have vf : MapsTo (v ∘ b) D D := by
    intro z hz
    have eq := (lev _ (mb (dp hz))).1
    rw [ab (dp hz),θV (bv hz)] at eq
    exact ⟨(us (vm (bv hz))).1,mem_closedBall_zero_iff.2 (eq.2 (mem_closedBall_zero_iff.1 hz.2))⟩
  let φ := PLEquiv.ofInverse a b ha hb ma mb ba ab
  let f : PLEquiv D D := PLEquiv.ofInverse (a ∘ u) (v ∘ b)
    (ha.comp (hu.mono du) (fun _ hz => vs (um (du hz)))) (hv.comp (hb.mono dp) bv) uf vf
    (fun z hz => (congrArg v (ba (vs (um (du hz))))).trans (vu _ (du hz)))
    (fun z hz => (congrArg a (uv _ (bv hz))).trans (ab (dp hz)))
  have level (x : D) : ‖(f.toHomeomorph x).val.2‖=r ↔ ‖x.val.2‖=r := by
    have h := lev _ (vs (um (du x.2)))
    rw [θg _ (du x.2)] at h
    change normN (a (u x))=r ↔ normN x=r
    grind
  refine ⟨r,hr.1,h1,du,φ,f,fun z hz => Subtype.ext (fa _ hz).1,fun i z => mk i _ z.2,fun z => ?_,fun z => ?_⟩
  · exact (and_iff_right (f.toHomeomorph z).2.1).trans (mem_sphere_zero_iff_norm.trans ((level z).trans (mem_sphere_zero_iff_norm.symm.trans (and_iff_right z.2.1).symm)))
  · exact congrArg a (ue _ (du z.2))

end TopComb.MW.LinearFrame.LML.TubeEquator
