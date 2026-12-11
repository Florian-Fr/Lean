module

public import TopComb.MW.LML.FixedAngularModel
public import TopComb.MW.LML.TubeContinuation

@[expose] public section

/-! # Coordinates on an interior angular wall of the continued annulus -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML.TubeWall

open Set Metric TauCeti UKCollar

local notation "V" => fun n : ℕ => Fin n → ℝ
local notation "W" => fun k p : ℕ => V k × V (p+1)
local notation "P" => fun k p : ℕ => (V (k+1) × ℝ) × V p

variable {k p : ℕ}

/-- The last normal coordinate points in the direction of the prescribed, earlier-time annulus. -/
def embed (t : ℝ) (z : W k p) : P k p := ((Fin.snoc z.1 t,1-z.2 (Fin.last p)),Fin.init z.2)

def project (z : P k p) : W k p := (Fin.init z.1.1,Fin.snoc z.2 (1-z.1.2))

def window (k p : ℕ) := CubeBd k ×ˢ Cube (p+1)

def level (k p : ℕ) (t : ℝ) := (continuedBase k ×ˢ Cube p) ∩ {z | angularHeight k z.1.1=t}

private def initCLM (m : ℕ) : V (m+1) →L[ℝ] V m := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.castSucc

private def embedAffine (k p : ℕ) (t : ℝ) : W k p →ᴬ[ℝ] P k p :=
  let x := (ContinuousLinearMap.fst ℝ (V k) (V (p+1))).toContinuousAffineMap
  let y := (ContinuousLinearMap.snd ℝ (V k) (V (p+1))).toContinuousAffineMap
  let last := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (p+1) => ℝ) (Fin.last p)).toContinuousAffineMap
  let ang := (snocL k).comp (x.prod (ContinuousAffineMap.const ℝ _ t))
  (ang.prod ((ContinuousAffineMap.const ℝ _ (1:ℝ)) - last.comp y)).prod ((initCLM p).toContinuousAffineMap.comp y)

private def projectAffine (k p : ℕ) : P k p →ᴬ[ℝ] W k p :=
  let b := (ContinuousLinearMap.fst ℝ (V (k+1) × ℝ) (V p)).toContinuousAffineMap
  let y := (ContinuousLinearMap.snd ℝ (V (k+1) × ℝ) (V p)).toContinuousAffineMap
  let x := (ContinuousLinearMap.fst ℝ (V (k+1)) ℝ).toContinuousAffineMap.comp b
  let s := (ContinuousLinearMap.snd ℝ (V (k+1)) ℝ).toContinuousAffineMap.comp b
  ((initCLM k).toContinuousAffineMap.comp x).prod ((snocL p).comp (y.prod (ContinuousAffineMap.const ℝ _ (1:ℝ) - s)))

theorem embed_pl (t : ℝ) (A : Set (W k p)) : TauCeti.IsPLOn (embed t) A := isPLOn_continuousAffineMap (embedAffine k p t) A

theorem embed_continuous (t : ℝ) : Continuous (embed (k:=k) (p:=p) t) := (embedAffine k p t).continuous

theorem project_pl (A : Set (P k p)) : TauCeti.IsPLOn project A := isPLOn_continuousAffineMap (projectAffine k p) A

theorem project_embed (t : ℝ) (z : W k p) : project (embed t z) = z := by
  obtain ⟨x,y⟩ := z
  simp [project,embed,Fin.init_snoc,Fin.snoc_init_self]

theorem embed_project {t : ℝ} {z : P k p} (hz : angularHeight k z.1.1 = t) : embed t (project z)=z := by
  obtain ⟨⟨x,s⟩,y⟩ := z
  change x (Fin.last k)=t at hz
  subst t
  simp [embed,project,Fin.init_snoc,Fin.snoc_init_self]

theorem embed_zero (t : ℝ) (x : V k) : embed (p:=p) t (x,0) = ((Fin.snoc x t,1),0) := by
  change (((Fin.snoc x t : V (k+1)),1-(0:ℝ)),(0:V p))=_
  rw [sub_zero]

theorem embed_mem {t : ℝ} (ht : t ∈ Ioo (-1) 1) {z : W k p} : embed t z ∈ level k p t ↔ z ∈ window k p := by
  obtain ⟨x,y⟩ := z
  have split := @snoc_mem_cube p (Fin.init y) (y (Fin.last p))
  rw [Fin.snoc_init_self] at split
  change (((Fin.snoc x t : V (k+1)) ∈ CubeBd (k+1) ∧ 1-y (Fin.last p) ∈ Icc (0:ℝ) 2) ∧ Fin.init y ∈ Cube p) ∧
    (Fin.snoc x t : V (k+1)) (Fin.last k) = t ↔ x ∈ CubeBd k ∧ y ∈ Cube (p+1)
  rw [snoc_angular_rim ht,Fin.snoc_last,split]
  simp only [mem_Icc]
  grind

theorem project_mem {t : ℝ} (ht : t ∈ Ioo (-1) 1) {z : P k p} (hz : z ∈ level k p t) : project z ∈ window k p :=
  (embed_mem ht).1 (by rw [embed_project hz.2];exact hz)

theorem window_poly (k p : ℕ) : IsCompactPolyhedron (window k p) :=
  isCompactPolyhedron_prod (L4.isCompactPolyhedron_sphere k) (isCell_cube (p+1)).isCompactPolyhedron

theorem level_poly {t : ℝ} (ht : t ∈ Ioo (-1) 1) : IsCompactPolyhedron (level k p t) := by
  have eq : embed t '' window k p=level k p t := Set.Subset.antisymm
    (by rintro _ ⟨z,h,rfl⟩;exact (embed_mem ht).2 h)
    (fun z hz => ⟨project z,project_mem ht hz,embed_project hz.2⟩)
  exact eq ▸ (window_poly k p).image (embed_pl t _)

end TopComb.MW.LinearFrame.LML.TubeWall
