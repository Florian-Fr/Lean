module

public import TopComb.MW.LinearFrame.Bridge.SwapModel

@[expose] public section

/-!
# The moving ball in the upper half of the model box

The moving sheet above the seam is a cup times a cube. We parametrize it by
`D^(k+1) × D^(q+ca)`, keeping the angular coordinate fixed pointwise on the seam.
The first disk's boundary gives the rim and the second disk's boundary gives the
part of the moving ball on the remaining faces of the box.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti Model SwapModel TopComb.UKCollar

variable {n k q ca β : ℕ}

/-! ## The cup disk with a prescribed rim -/

/-- Inverse of the scalar clamp at depth `3/2`. Applying this coordinate by
coordinate before the cup map makes the angular coordinates at its rim exact. -/
def rimWarp (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => hInv (5 / 2) (3 / 2) (x i)

private theorem fC_isPLOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f : E → ℝ} (hf : TauCeti.IsPLOn f S) :
    TauCeti.IsPLOn (fun x => fC (5 / 2) (3 / 2) (f x)) S := by
  refine (isPLOn_max hf (isPLOn_add
    (isPLOn_const_mul hf (7 / 2)) (isPLOn_const' (-1) S))).congr ?_
  intro x _
  change max (f x) ((1 + (5 : ℝ) / 2) * f x + 3 / 2 - 5 / 2) =
    max (f x) (7 / 2 * f x + -1)
  apply congrArg (max (f x))
  ring

private theorem isPLOn_rimWarp : TauCeti.IsPLOn (rimWarp (n := n)) univ := by
  refine isPLOn_pi fun i => ?_
  have H : TauCeti.IsPLOn (fun x : Fin n → ℝ => x i) univ := isPLOn_continuousAffineMap
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).toContinuousAffineMap univ
  refine (isPLOn_add (fC_isPLOn (isPLOn_max H (isPLOn_const' 0 univ)))
    (isPLOn_neg (fC_isPLOn (isPLOn_max (isPLOn_neg H) (isPLOn_const' 0 univ))))).congr ?_
  intro x _
  symm
  change fC (5 / 2) (3 / 2) (max (x i) 0) + -fC (5 / 2) (3 / 2) (max (-x i) 0) =
    hInv (5 / 2) (3 / 2) (x i)
  rcases le_total 0 (x i) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), fC_zero (by norm_num),
      hInv_of_nonneg h, neg_zero, add_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), fC_zero (by norm_num),
      hInv_of_nonpos (by norm_num) h, zero_add]

private theorem rimWarp_maps :
    MapsTo (rimWarp (n := n)) (Cube n) (closedBall 0 (1 + 3 / 2)) := by
  intro x hx
  rw [mem_closedBall_zero_iff]
  refine (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 + 3 / 2)).2 fun j => ?_
  rw [Real.norm_eq_abs]
  change |hInv (5 / 2) (3 / 2) (x j)| ≤ 1 + 3 / 2
  rw [abs_hInv (by norm_num), ← fC_one (K := (5 : ℝ) / 2) (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  exact fC_mono (by norm_num) ((abs_le_norm' x j).trans (mem_closedBall_zero_iff.1 hx))

private theorem rimWarp_inj : Function.Injective (rimWarp (n := n)) := by
  intro x y h
  funext j
  have H := congrArg (hC (5 / 2) (3 / 2)) (congrFun h j)
  simpa only [rimWarp, hC_hInv (by norm_num : (0 : ℝ) < 5 / 2)
    (by norm_num : (3 : ℝ) / 2 ≤ 5 / 2)] using H

private theorem image_rimWarp :
    (rimWarp (n := n)) '' Cube n = closedBall 0 (1 + 3 / 2) := by
  refine Subset.antisymm (image_subset_iff.2 rimWarp_maps) ?_
  intro y hy
  refine ⟨fun j => hC (5 / 2) (3 / 2) (y j), mem_closedBall_zero_iff.2
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_), ?_⟩
  · rw [Real.norm_eq_abs, abs_hC (by norm_num) (by norm_num)]
    exact gC_le_one (by norm_num) ((abs_le_norm' y j).trans (mem_closedBall_zero_iff.1 hy))
  · funext j
    exact hInv_hC (t := y j) (by norm_num) (by norm_num)

private theorem rimWarp_norm {x : Fin n → ℝ} (hx : ‖x‖ = 1) : ‖rimWarp x‖ = 1 + 3 / 2 := by
  have hp := mem_closedBall_zero_iff.1 (rimWarp_maps (mem_closedBall_zero_iff.2 hx.le))
  obtain ⟨j, hj⟩ := exists_abs_eq_norm x (by rw [hx]; norm_num)
  have h : |rimWarp x j| = 1 + 3 / 2 := by
    rw [rimWarp, abs_hInv (by norm_num), hj, hx, fC_one (by norm_num)]
  exact hp.antisymm (h ▸ abs_le_norm' _ j)

/-- A PL parametrization of the cup, from height `1/2` at the rim to `2` at the lid. -/
def cupDisk (x : Fin n → ℝ) : (Fin n → ℝ) × ℝ :=
  cupMap 2 1 (3 / 2) (rimWarp x)

theorem isPLOn_cupDisk : TauCeti.IsPLOn (cupDisk (n := n)) univ :=
  isPLOn_cupMap.comp isPLOn_rimWarp (mapsTo_univ _ _)

theorem cupDisk_inj : InjOn (cupDisk (n := n)) (Cube n) :=
  (injOn_cupMap (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (1 : ℝ) * 1 = 1)).comp
    rimWarp_inj.injOn rimWarp_maps

theorem image_cupDisk : cupDisk '' Cube n = cupSet (d := n) 2 1 (3 / 2) := by
  change (cupMap 2 1 (3 / 2) ∘ rimWarp) '' Cube n = _
  rw [image_comp, image_rimWarp, image_cupMap (by norm_num)]

/-- Every angular coordinate is unchanged on the rim. -/
theorem cupDisk_apply_rim {x : Fin n → ℝ} (hx : x ∈ CubeBd n) :
    cupDisk x = (x, 1 / 2) := by
  have hn := rimWarp_norm (mem_sphere_zero_iff_norm.1 hx)
  have hdepth : depth (rimWarp x) = 3 / 2 := by norm_num [depth, hn]
  apply Prod.ext
  · funext j
    change hC (3 / 2 + 1) (depth (rimWarp x)) (hInv (5 / 2) (3 / 2) (x j)) = x j
    rw [hdepth, show (3 : ℝ) / 2 + 1 = 5 / 2 by norm_num, hC_hInv (by norm_num) (by norm_num)]
  · change 2 - 1 * depth (rimWarp x) = 1 / 2
    rw [hdepth]
    norm_num

theorem cupDisk_height_eq_half {x : Fin n → ℝ} (hx : x ∈ Cube n) :
    (cupDisk x).2 = 1 / 2 ↔ x ∈ CubeBd n := by
  refine ⟨fun hs => ?_, fun h => congrArg Prod.snd (cupDisk_apply_rim h)⟩
  have hmem : cupDisk x ∈ cupSet 2 1 (3 / 2) := image_cupDisk ▸ mem_image_of_mem _ hx
  obtain h | h := hmem
  · linarith [h.2]
  · have hbd : (cupDisk x).1 ∈ CubeBd n := mem_sphere_zero_iff_norm.2 h.1
    have eq := cupDisk_inj hx (sphere_subset_closedBall hbd) (by
      rw [cupDisk_apply_rim hbd]
      exact Prod.ext rfl hs)
    rwa [eq]

/-! ## The moving ball -/

/-- The moving sheet inside the closed upper box, in the model coordinates. -/
def upperMoving (k q ca β : ℕ) : Set (Pt k q ca β) :=
  (modelBox k q ca β ∩ {z | 1 / 2 ≤ z.s}) ∩ P0 k q ca β

theorem upperMoving_iff {z : Pt k q ca β} :
    z ∈ upperMoving k q ca β ↔
      (z.x, z.s) ∈ cupSet 2 1 (3 / 2) ∧ z.w ≤ 2 ∧ z.b = 0 := by
  constructor
  · rintro ⟨⟨⟨_, _, _, hy, ha, _⟩, hlow⟩, hb, h⟩
    have hs : 1 / 2 ≤ z.s := hlow
    refine ⟨?_, max_le hy ha, hb⟩
    rcases h with ⟨he, _⟩ | ⟨hx, _, hz⟩ | ⟨hx, hz⟩
    · linarith
    · exact Or.inr ⟨hx, 2 - z.s, ⟨by linarith, by linarith⟩, by ring⟩
    · exact Or.inl ⟨hx, hz⟩
  · rintro ⟨hcup, hw, hb⟩
    have hy := (max_le_iff.1 hw).1
    have ha := (max_le_iff.1 hw).2
    have hb' : ‖z.b‖ ≤ 1 := by rw [hb, norm_zero]; norm_num
    rcases hcup with ⟨hx, hs⟩ | ⟨hx, r, ⟨hr0, hr1⟩, hs⟩
    · change ‖z.x‖ ≤ 1 at hx
      change z.s = 2 at hs
      exact ⟨⟨⟨by linarith, by linarith, by linarith, hy, ha, hb'⟩, by change 1 / 2 ≤ z.s; linarith⟩,
        hb, Or.inr (Or.inr ⟨hx, hs⟩)⟩
    · change ‖z.x‖ = 1 at hx
      change z.s = 2 - 1 * r at hs
      exact ⟨⟨⟨by linarith, by linarith, by linarith, hy, ha, hb'⟩, by change 1 / 2 ≤ z.s; linarith⟩,
        hb, Or.inr (Or.inl ⟨hx, by linarith, by linarith⟩)⟩

/-- The cup disk times the `q + ca` parameters transverse to its rim. -/
def upperCupMap (z : Wsp k q ca) : Pt k q ca β :=
  toPt (cupDisk z.1).2 (cupDisk z.1).1 ((2 : ℝ) • z.2)

theorem isPLOn_upperCupMap : TauCeti.IsPLOn (upperCupMap (k := k) (q := q) (ca := ca) (β := β)) univ := by
  have h₁ : TauCeti.IsPLOn (fun z : Wsp k q ca => cupDisk z.1) univ := isPLOn_cupDisk.comp
    (isPLOn_continuousAffineMap (ContinuousLinearMap.fst ℝ (Fin (k + 1) → ℝ) (Fin (q + ca) → ℝ)).toContinuousAffineMap univ)
    (mapsTo_univ _ _)
  have h₂ : TauCeti.IsPLOn (fun z : Wsp k q ca => split ((2 : ℝ) • z.2)) univ :=
    (isPLOn_split univ).comp (isPLOn_continuousAffineMap
      ((2 : ℝ) • ContinuousLinearMap.snd ℝ (Fin (k + 1) → ℝ) (Fin (q + ca) → ℝ)).toContinuousAffineMap univ) (mapsTo_univ _ _)
  refine (TauCeti.IsPLOn.prodMk (isPLOn_prod_iff.1 h₁).2 (TauCeti.IsPLOn.prodMk (isPLOn_prod_iff.1 h₁).1
    (TauCeti.IsPLOn.prodMk (isPLOn_prod_iff.1 h₂).1 (TauCeti.IsPLOn.prodMk (isPLOn_prod_iff.1 h₂).2
    (isPLOn_continuousAffineMap (0 : Wsp k q ca →L[ℝ] (Fin β → ℝ)).toContinuousAffineMap
      univ))))).congr fun _ _ => rfl

/-- The seam map fixes the angular coordinate and rescales the unit transverse cube to radius two. -/
theorem upperCupMap_rim {x : Fin (k + 1) → ℝ} (hx : x ∈ CubeBd (k + 1))
    (u : Fin (q + ca) → ℝ) :
    upperCupMap (β := β) (x, u) = toPt (1 / 2) x ((2 : ℝ) • u) := by
  simp only [upperCupMap, cupDisk_apply_rim hx]

theorem w_upperCupMap (z : Wsp k q ca) : (upperCupMap (β := β) z).w = 2 * ‖z.2‖ := by
  rw [upperCupMap, w_toPt, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]

theorem upperCupMap_inj :
    InjOn (upperCupMap (β := β)) (Cube (k + 1) ×ˢ Cube (q + ca)) := by
  intro z hz z' hz' h
  simp only [upperCupMap, toPt, Prod.mk.injEq] at h
  obtain ⟨hs, hx, hy, ha, _⟩ := h
  exact Prod.ext (cupDisk_inj hz.1 hz'.1 (Prod.ext hx hs)) (smul_right_injective _ two_ne_zero
    (injective_split (Prod.ext hy ha)))

theorem image_upperCupMap :
    upperCupMap '' (Cube (k + 1) ×ˢ Cube (q + ca)) = upperMoving k q ca β := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine upperMoving_iff.2 ⟨?_, ?_, rfl⟩
    · exact image_cupDisk ▸ mem_image_of_mem cupDisk hp.1
    · rw [w_upperCupMap]
      linarith [mem_closedBall_zero_iff.1 hp.2]
  · rw [upperMoving_iff]
    rintro ⟨hcup, hw, hb⟩
    rw [← image_cupDisk] at hcup
    obtain ⟨x, hx, he⟩ := hcup
    set u := Fin.append z.y z.a with hu
    have hun : ‖u‖ ≤ 2 := by rw [hu, ← norm_split_eq, split_append]; exact hw
    have he' : (2 : ℝ) • (1 / 2 : ℝ) • u = u := by rw [smul_smul]; norm_num
    refine ⟨(x, (1 / 2 : ℝ) • u), ⟨hx, mem_closedBall_zero_iff.2 ?_⟩, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith
    · calc
        _ = (z.s, z.x, z.y, z.a, (0 : Fin β → ℝ)) := by
          simp only [upperCupMap, toPt, he, he']
          rw [hu, split_append]
        _ = z := by rw [← hb]

/-- The upper moving-ball parametrization, with PL inverse on its image. -/
def upperCupEquiv : PLEquiv (Cube (k + 1) ×ˢ Cube (q + ca)) (upperMoving k q ca β) :=
  PLEquiv.ofInjOn' (isCompactPolyhedron_prod (isCell_closedBall_zero 1).isCompactPolyhedron
    (isCell_closedBall_zero 1).isCompactPolyhedron)
    (isPLOn_upperCupMap.mono (subset_univ _)) upperCupMap_inj image_upperCupMap

/-- Preimage of the seam within the moving ball. -/
theorem upperCupMap_seam_iff (z : Wsp k q ca) (hx : z.1 ∈ Cube (k + 1)) :
    (upperCupMap (β := β) z).s = 1 / 2 ↔ z.1 ∈ CubeBd (k + 1) :=
  cupDisk_height_eq_half hx

/-- Preimage of the complementary transverse faces within the moving ball. -/
theorem upperCupMap_side_iff (z : Wsp k q ca) :
    (upperCupMap (β := β) z).w = 2 ↔ z.2 ∈ CubeBd (q + ca) := by
  rw [w_upperCupMap, mem_sphere_zero_iff_norm]
  constructor <;> intro h <;> linarith

end TopComb.MW.LinearFrame.LML
