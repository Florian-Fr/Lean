module

public import TopComb.MW.LML.TubeEquatorBoundedGauge

@[expose] public section

/-! # Realizing a compact equatorial germ without changing its values near the core -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML.TubeEquator

open Set Metric TauCeti UKCollar
local notation "V" => fun n : ℕ => Fin n → ℝ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {B : Set E} {n : ℕ} {U V' A : Set (E × V n)}

/-- The marked portion of an outer normal shell retracts radially to the marked
portion of its inner sphere in the explicit PL shell coordinates. -/
def SupportsShell (B : Set E) (n : ℕ) (A : Set (E × V n)) : Prop :=
  ∀ r : ℝ, 0<r → r<1 → ∀ z : B ×ˢ CubeBd n, ∀ t ∈ Icc r 1,
    diskShell r z.val t ∈ A → diskRadius r z.val ∈ A

/-- A compact, two-sided marked germ over a compact polyhedron admits a genuine
product automorphism equal to the original germ on a uniform closed normal
disk. All the marked points and all specified base blocks are retained. -/
theorem exists_bounded_germ (hB : IsCompactPolyhedron B) (hU : IsCompactPolyhedron U)
    (us : U ⊆ B ×ˢ Cube n) (vs : V' ⊆ B ×ˢ Cube n) (g : PLEquiv U V')
    {σ : ℝ} (hσ : 0<σ) (margin : normalDisk B n σ ⊆ U ∩ V') (hA : IsCompactPolyhedron A)
    (asub : A ⊆ B ×ˢ Cube n) (za : B ×ˢ {(0 : V n)} ⊆ A)
    (ga : g.MapsPair A A) (fix : ∀ z : U, z.val ∈ A → (g.toHomeomorph z).val=z.val)
    (support : SupportsShell B n A) {ι : Type} [Finite ι] (K : ι → Set E) (hK : ∀ i, IsCompactPolyhedron (K i))
    (ks : ∀ i, K i ⊆ B) (gm : ∀ i, g.MapsPair (K i ×ˢ Cube n) (K i ×ˢ Cube n)) :
    ∃ (F : PLEquiv (B ×ˢ Cube n) (B ×ˢ Cube n)) (r : ℝ), 0<r ∧ r<1 ∧
      ∃ sub : normalDisk B n r ⊆ U,
        (∀ z : normalDisk B n r, (F.toHomeomorph ⟨z.val,us (sub z.2)⟩).val=(g.toHomeomorph ⟨z.val,sub z.2⟩).val) ∧
        (∀ z : B ×ˢ Cube n, z.val ∈ A → F.toHomeomorph z=z) ∧ ∀ i, F.MapsPair (K i ×ˢ Cube n) (K i ×ˢ Cube n) := by
  obtain ⟨r,hr,h1,sub,φ,f,φfix,φm,fs,act⟩ := exists_normalized_germ hB hU us vs g hσ margin hA asub za ga fix K hK ks
  obtain ⟨H,b,inner,rad,shell⟩ := exists_shell_extension hB hr h1 f fs
  let P := B ×ˢ Cube n
  let Z := B ×ˢ CubeBd n
  let D := normalDisk B n r
  let F := H.trans φ.symm
  have fg (z : D) : (F.toHomeomorph ⟨z.val,us (sub z.2)⟩).val=(g.toHomeomorph ⟨z.val,sub z.2⟩).val := by
    let x : P := ⟨z.val,us (sub z.2)⟩
    let y : P := ⟨(g.toHomeomorph ⟨z.val,sub z.2⟩).val,vs (g.toHomeomorph _).2⟩
    exact congrArg Subtype.val (show F.toHomeomorph x=y from φ.toHomeomorph.symm_apply_eq.2 (Subtype.ext ((inner z).trans (act z))))
  have shellrep (z : P) (h : r ≤ ‖z.val.2‖) : ∃ x : Z, ∃ t ∈ Icc r 1, z.val=diskShell r x.val t := by
    have sh : z.val.2 ∈ cubeShell n r := ⟨h,mem_closedBall_zero_iff.1 z.2.2⟩
    have laws := cubeShell_inverseLaws n r hr
    let u := cubeShellInverse r z.val.2
    exact ⟨⟨(z.val.1,u.1),z.2.1,(laws.2.1 sh).1⟩,u.2,(laws.2.1 sh).2,Prod.ext rfl (laws.2.2.2 sh).symm⟩
  have base_g (i : ι) (z : U) : (g.toHomeomorph z).val.1 ∈ K i ↔ z.val.1 ∈ K i :=
    (and_iff_left (vs (g.toHomeomorph z).2).2).symm.trans ((gm i z).trans (and_iff_left (us z.2).2))
  have base_φ (i : ι) (z : P) : (φ.toHomeomorph z).val.1 ∈ K i ↔ z.val.1 ∈ K i :=
    (and_iff_left (φ.toHomeomorph z).2.2).symm.trans ((φm i z).trans (and_iff_left z.2.2))
  have base_f (i : ι) (z : D) : (f.toHomeomorph z).val.1 ∈ K i ↔ z.val.1 ∈ K i := by
    rw [act z];exact (base_φ i _).trans (base_g i _)
  have base_b (i : ι) (z : Z) : (b.toHomeomorph z).val.1 ∈ K i ↔ z.val.1 ∈ K i := by
    obtain ⟨h,he⟩ := rad z
    exact (congrArg Prod.fst he) ▸ base_f i ⟨_,h⟩
  have base_H (i : ι) (z : P) : (H.toHomeomorph z).val.1 ∈ K i ↔ z.val.1 ∈ K i := by
    rcases le_total ‖z.val.2‖ r with l|l
    · let x : D := ⟨z.val,z.2.1,mem_closedBall_zero_iff.2 l⟩
      exact (congrArg Prod.fst (inner x)).symm ▸ base_f i x
    · obtain ⟨x,t,ht,eq⟩ := shellrep z l
      obtain ⟨h,act'⟩ := shell x t ht
      have zz : z=⟨_,h⟩ := Subtype.ext eq
      rw [zz,act'];exact base_b i x
  refine ⟨F,r,hr,h1,sub,fg,fun z hz => ?_,fun i z => ?_⟩
  · rcases le_total ‖z.val.2‖ r with l|l
    · let x : D := ⟨z.val,z.2.1,mem_closedBall_zero_iff.2 l⟩
      exact Subtype.ext ((fg x).trans (fix _ hz))
    · obtain ⟨x,t,ht,eq⟩ := shellrep z l
      have hxA : diskRadius r x.val ∈ A := support r hr h1 x t ht (eq ▸ hz)
      obtain ⟨h,rad'⟩ := rad x
      let d : D := ⟨_,h⟩
      let v : U := ⟨d.val,sub h⟩
      let w : P := ⟨d.val,us v.2⟩
      have gv : (⟨(g.toHomeomorph v).val,vs (g.toHomeomorph v).2⟩ : P)=w := Subtype.ext (fix v hxA)
      have fd : (f.toHomeomorph d).val=d.val := (act d).trans ((congrArg (fun q => (φ.toHomeomorph q).val) gv).trans (congrArg Subtype.val (φfix _ hxA)))
      have eb : b.toHomeomorph x=x := by
        have eqr : diskRadius r (b.toHomeomorph x).val=diskRadius r x.val := rad'.symm.trans fd
        have ebx := congrArg (fun z : E × V n => z.1) eqr
        have eby := congrArg (fun z : E × V n => z.2) eqr
        exact Subtype.ext (Prod.ext ebx (smul_right_injective _ hr.ne' eby))
      obtain ⟨v',he⟩ := shell x t ht
      have zz : z=⟨_,v'⟩ := Subtype.ext eq
      apply φ.toHomeomorph.symm_apply_eq.2
      rw [φfix z hz]
      exact Subtype.ext ((congrArg (fun a => (H.toHomeomorph a).val) zz).trans (he.trans ((congrArg (fun q => diskShell r q.val t) eb).trans eq.symm)))
  · have inv := (base_φ i (φ.toHomeomorph.symm (H.toHomeomorph z))).symm
    rw [Homeomorph.apply_symm_apply] at inv
    exact (and_iff_left (F.toHomeomorph z).2.2).trans (inv.trans ((base_H i z).trans (and_iff_left z.2.2).symm))

end TopComb.MW.LinearFrame.LML.TubeEquator
