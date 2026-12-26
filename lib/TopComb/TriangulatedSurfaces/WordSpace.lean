module

public import TopComb.Manifold.TopologicalSurface.WordMoves

/-!
# Polygons with labelled sides

A word in the letters `a, b, …` and their inverses labels the sides of a polygon in their cyclic
order. The space of the word is the polygon with any two sides with the same letter glued, in the
direction that is given by the exponents.

* `TopComb.TriangulatedSurfaces.PolygonSpace w`: the space of a finite family of labelled polygons,
  and `TopComb.TriangulatedSurfaces.WordSpace u` for one polygon.
* `TopComb.TriangulatedSurfaces.nonempty_homeomorph_of_sides`: rotations, reflections and new names
  for the letters do not change the space.
* `TopComb.TriangulatedSurfaces.nonempty_homeomorph_merge`: **cutting and pasting.** Two polygons
  with the words `u c` and `v c⁻¹`, where `c` does not occur in `u` and `v`, give the polygon with
  the word `u v`.
* `TopComb.TriangulatedSurfaces.nonempty_homeomorph_cancel`: the word `u a a⁻¹` can be replaced by
  `u`, if `u` is not empty and does not contain the letter `a`.
-/

@[expose] public section

open Set Topology Function TopComb.Surface

namespace TopComb.TriangulatedSurfaces

/-- A letter with its exponent: `(a, true)` is `a` and `(a, false)` is `a⁻¹`. -/
abbrev Letter : Type := ℕ × Bool

section

variable {ι : Type}

/-- The gluing of the sides of a family of polygons, whose sides are labelled by the words `w i`:
two different sides with the same letter are glued, with reversed parameter if the exponents are
different. -/
def SidesRel (w : ι → List Letter) (p q : Σ _ : ι, Disk) : Prop :=
  ∃ (i j : ι) (k l a : ℕ) (s t : Bool), (w i)[k]? = some (a, s) ∧ (w j)[l]? = some (a, t) ∧
    (i, k) ≠ (j, l) ∧ ∃ τ ∈ Icc (0 : ℝ) 1, p = ⟨i, edgeDisk (w i).length k τ⟩ ∧
      q = ⟨j, edgeDisk (w j).length l (flipParam (xor s t) τ)⟩

/-- The space of a family of polygons whose sides are labelled by words. -/
def PolygonSpace (w : ι → List Letter) : Type := Quot (SidesRel w)

instance (w : ι → List Letter) : TopologicalSpace (PolygonSpace w) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The word of one polygon. -/
abbrev single (u : List Letter) : Unit → List Letter := fun _ => u

/-- The words of two polygons. -/
abbrev pairWords (u v : List Letter) : Bool → List Letter := fun i => bif i then u else v

/-- **The space of a word**: the polygon with the sides `u`, any two sides with the same letter
glued. -/
abbrev WordSpace (u : List Letter) : Type := PolygonSpace (single u)

/-- Homeomorphisms of the discs that permute the sides and preserve the gluing. The side `k` of the
polygon `i` is mapped to the side `ρ i k`, with reversed direction if `ε i`, and the letter `a` is
replaced by `g a`, with the other exponent if `σ a`. -/
theorem nonempty_homeomorph_of_sides [Finite ι] {w w' : ι → List Letter}
    (hlen : ∀ i, (w' i).length = (w i).length) (h : ι → Disk ≃ₜ Disk) (ρ : ι → ℕ → ℕ)
    (ε : ι → Bool) (g : ℕ → ℕ) (σ : ℕ → Bool)
    (hh : ∀ i, ∀ k < (w i).length, ∀ τ ∈ Icc (0 : ℝ) 1,
      h i (edgeDisk (w i).length k τ) = edgeDisk (w i).length (ρ i k) (flipParam (ε i) τ))
    (hρ : ∀ i, ∀ k < (w i).length, ∀ l < (w i).length, ρ i k = ρ i l → k = l)
    (hρs : ∀ i, ∀ k < (w i).length, ∃ l < (w i).length, ρ i l = k)
    (hg : ∀ (i j : ι) (k l a b : ℕ) (s t : Bool), (w i)[k]? = some (a, s) →
      (w j)[l]? = some (b, t) → g a = g b → a = b)
    (hw : ∀ (i : ι) (k a : ℕ) (s : Bool), (w i)[k]? = some (a, s) →
      (w' i)[ρ i k]? = some (g a, xor (xor s (ε i)) (σ a))) :
    Nonempty (PolygonSpace w ≃ₜ PolygonSpace w') := by
  have hlt : ∀ {i k x}, (w i)[k]? = some x → k < (w i).length := fun hx =>
    (List.getElem?_eq_some_iff.1 hx).1
  refine ⟨quotHomeomorphOfMap (sigmaDisk h) (isQuotientMap_of_compact (continuous_sigmaDisk h)
    (surjective_sigmaDisk h)) (fun p q hpq => ?_) ?_ ?_⟩
  · rw [injective_sigmaDisk h hpq]
    exact .refl _
  · rintro p q ⟨i, j, k, l, a, s, t, h1, h2, h3, τ, hτ, rfl, rfl⟩
    refine .rel _ _ ⟨i, j, ρ i k, ρ j l, g a, _, _, hw _ _ _ _ h1, hw _ _ _ _ h2, ?_,
      flipParam (ε i) τ, flipParam_mem hτ, ?_, ?_⟩
    · rintro h4
      obtain ⟨rfl, h5⟩ := Prod.mk.inj h4
      exact h3 (by rw [hρ i k (hlt h1) l (hlt h2) h5])
    · rw [hlen]
      exact congrArg (Sigma.mk i) (hh i k (hlt h1) τ hτ)
    · rw [hlen]
      refine congrArg (Sigma.mk j) ((hh j l (hlt h2) _ (flipParam_mem hτ)).trans ?_)
      rw [flipParam_flipParam_xor, flipParam_flipParam_xor]
      congr 2
      cases s <;> cases t <;> cases ε i <;> cases ε j <;> cases σ a <;> rfl
  · rintro p q ⟨i, j, k', l', b, s', t', h1, h2, h3, τ, hτ, rfl, rfl⟩
    have h1' := hlen i ▸ (List.getElem?_eq_some_iff.1 h1).1
    have h2' := hlen j ▸ (List.getElem?_eq_some_iff.1 h2).1
    obtain ⟨k, hk, rfl⟩ := hρs i k' h1'
    obtain ⟨l, hl, rfl⟩ := hρs j l' h2'
    obtain ⟨⟨a, s⟩, h4⟩ : ∃ x, (w i)[k]? = some x := ⟨_, List.getElem?_eq_getElem hk⟩
    obtain ⟨⟨a', t⟩, h5⟩ : ∃ x, (w j)[l]? = some x := ⟨_, List.getElem?_eq_getElem hl⟩
    have h6 := hw i k a s h4
    have h7 := hw j l a' t h5
    rw [h1, Option.some.injEq, Prod.mk.injEq] at h6
    rw [h2, Option.some.injEq, Prod.mk.injEq] at h7
    obtain rfl := hg i j k l a a' s t h4 h5 (h6.1.symm.trans h7.1)
    refine ⟨⟨i, edgeDisk (w i).length k (flipParam (ε i) τ)⟩,
      ⟨j, edgeDisk (w j).length l (flipParam (xor s t) (flipParam (ε i) τ))⟩, ?_, ?_,
      .rel _ _ ⟨i, j, k, l, a, s, t, h4, h5, ?_, _, flipParam_mem hτ, rfl, rfl⟩⟩
    · rw [hlen]
      refine congrArg (Sigma.mk i) ((hh i k hk _ (flipParam_mem hτ)).trans ?_)
      rw [flipParam_flipParam]
    · rw [hlen]
      refine congrArg (Sigma.mk j) ((hh j l hl _ (flipParam_mem (flipParam_mem hτ))).trans ?_)
      rw [flipParam_flipParam_xor, flipParam_flipParam_xor, h6.2, h7.2]
      congr 2
      cases s <;> cases t <;> cases ε i <;> cases ε j <;> cases σ a <;> rfl
    · rintro h8
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h8
      exact h3 rfl

end

/-! ### Rotations, inverses and renaming -/

theorem rotate_edgeDisk {m r k : ℕ} (hk : k < m) (hr : r < m) (τ : ℝ) :
    (AngleMap.rotate ((r : ℝ) / m)).diskHomeomorph (edgeDisk m k τ) =
      edgeDisk m ((k + r) % m) τ := by
  obtain ⟨n, hn⟩ := edgeTurn_rot (by omega) hk hr τ
  rw [edgeDisk, AngleMap.diskHomeomorph_polarD, AngleMap.rotate_apply, hn, polarD_add_int]
  rfl

theorem diskConj_edgeDisk {m k : ℕ} (hk : k < m) (τ : ℝ) :
    diskConj (edgeDisk m k τ) = edgeDisk m (m - 1 - k) (1 - τ) := by
  rw [edgeDisk, diskConj_polarD, ← polarD_add_int 1 one_mem_Icc _ 1]
  unfold edgeDisk
  congr 1
  simp only [edgeTurn]
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  field_simp
  ring

/-- The inverse of a word: the letters in the opposite order with the other exponents. -/
def invWord (u : List Letter) : List Letter := (u.map fun x => (x.1, !x.2)).reverse

/-- The new position of the `k`-th letter if `v ++ u` is replaced by `u ++ v`, and `v` has `r`
letters. -/
theorem getElem?_append_comm (u v : List Letter) {k : ℕ} (hk : k < (u ++ v).length) :
    (v ++ u)[(k + v.length) % (u ++ v).length]? = (u ++ v)[k]? := by
  rw [List.length_append] at hk ⊢
  rcases lt_or_ge k u.length with h | h
  · rw [Nat.mod_eq_of_lt (by omega), List.getElem?_append_left h,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), List.getElem?_append_right h,
      List.getElem?_append_left (by omega)]
    congr 1
    omega

/-- The words of two polygons can be rotated separately. -/
theorem nonempty_homeomorph_rotate {ι : Type} [Finite ι] (u v : ι → List Letter) :
    Nonempty (PolygonSpace (fun i => u i ++ v i) ≃ₜ PolygonSpace fun i => v i ++ u i) := by
  classical
  have hlen : ∀ i, (v i ++ u i).length = (u i ++ v i).length := fun i => by simp [add_comm]
  let r : ι → ℕ := fun i => (v i).length % (u i ++ v i).length
  have hr : ∀ i k, k < (u i ++ v i).length → r i < (u i ++ v i).length := fun i k hk =>
    Nat.mod_lt _ (by omega)
  refine nonempty_homeomorph_of_sides hlen
    (fun i => (AngleMap.rotate ((r i : ℝ) / (u i ++ v i).length)).diskHomeomorph)
    (fun i k => (k + r i) % (u i ++ v i).length) (fun _ => false) id (fun _ => false)
    (fun i k hk τ _ => rotate_edgeDisk hk (hr i k hk) τ) (fun i k hk l hl h => ?_)
    (fun i k hk => ?_) (fun _ _ _ _ _ _ _ _ _ _ h => h) (fun i k a s h => ?_)
  · have h1 := unrot_rot hk (hr i k hk)
    rw [h, unrot_rot hl (hr i l hl)] at h1
    exact h1.symm
  · exact ⟨_, Nat.mod_lt _ (by omega), rot_unrot hk (hr i k hk)⟩
  · have hk := (List.getElem?_eq_some_iff.1 h).1
    simp only [r, Nat.add_mod_mod, getElem?_append_comm _ _ hk, h, id, Bool.xor_false]

/-- The words of the polygons can be replaced by their inverses. -/
theorem nonempty_homeomorph_inv {ι : Type} [Finite ι] (w : ι → List Letter) (ε : ι → Bool) :
    Nonempty (PolygonSpace w ≃ₜ PolygonSpace fun i => bif ε i then invWord (w i) else w i) := by
  refine nonempty_homeomorph_of_sides (fun i => by cases ε i <;> simp [invWord])
    (fun i => bif ε i then diskConj else Homeomorph.refl _)
    (fun i k => bif ε i then (w i).length - 1 - k else k) ε id (fun _ => false)
    (fun i k hk τ _ => ?_) (fun i k hk l hl => ?_) (fun i k hk => ?_)
    (fun _ _ _ _ _ _ _ _ _ _ h => h) (fun i k a s h => ?_)
  · cases ε i
    · rfl
    · exact diskConj_edgeDisk hk τ
  · cases ε i
    · exact id
    · simp only [Bool.cond_true]
      omega
  · cases ε i
    · exact ⟨k, hk, rfl⟩
    · refine ⟨(w i).length - 1 - k, by omega, ?_⟩
      simp only [Bool.cond_true]
      omega
  · have hk := (List.getElem?_eq_some_iff.1 h).1
    cases ε i
    · simpa using h
    · simp only [Bool.cond_true, invWord]
      rw [List.getElem?_reverse (by simp only [List.length_map]; omega), List.length_map,
        show (w i).length - 1 - ((w i).length - 1 - k) = k by omega, List.getElem?_map, h]
      simp

/-- New names for the letters, and new signs for the exponents. -/
theorem nonempty_homeomorph_rename {ι : Type} [Finite ι] (w : ι → List Letter) (g : ℕ → ℕ)
    (σ : ℕ → Bool)
    (hg : ∀ i j, ∀ x ∈ w i, ∀ y ∈ w j, g x.1 = g y.1 → x.1 = y.1) :
    Nonempty (PolygonSpace w ≃ₜ
      PolygonSpace fun i => (w i).map fun x => (g x.1, xor x.2 (σ x.1))) := by
  refine nonempty_homeomorph_of_sides (fun i => by simp) (fun _ => Homeomorph.refl _)
    (fun _ k => k) (fun _ => false) g σ (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => id)
    (fun _ k hk => ⟨k, hk, rfl⟩) (fun i j k l a b s t h1 h2 h3 => ?_) (fun i k a s h => ?_)
  · exact hg i j _ (List.mem_of_getElem? h1) _ (List.mem_of_getElem? h2) h3
  · simp only [List.getElem?_map, h, Option.map_some, Bool.xor_false]

/-! ### Cutting and pasting -/

/-- The polygon with the word `u v`, cut along a diagonal. -/
theorem nonempty_homeomorph_merge {u v : List Letter} (hu : u ≠ []) (hv : v ≠ []) {c : ℕ}
    (hcu : ∀ x ∈ u, x.1 ≠ c) (hcv : ∀ x ∈ v, x.1 ≠ c) :
    Nonempty (PolygonSpace (pairWords (u ++ [(c, true)]) (v ++ [(c, false)])) ≃ₜ
      WordSpace (u ++ v)) := by
  have hu' := List.length_pos_iff.2 hu
  have hv' := List.length_pos_iff.2 hv
  have hm₁ : 2 ≤ u.length + 1 := by omega
  have hm₂ : 2 ≤ v.length + 1 := by omega
  let F₁ : Disk → Disk := fun z => mergeG hm₁ hm₂ (squashUpD (mergeA₁ hm₁ z))
  let F₂ : Disk → Disk := fun z => mergeG hm₁ hm₂ (squashDownD (mergeA₂ hm₂ z))
  have hm : u.length + 1 + (v.length + 1) - 2 = (u ++ v).length := by
    rw [List.length_append]; omega
  have hF₁ : ∀ k < u.length, ∀ τ ∈ Icc (0 : ℝ) 1,
      F₁ (edgeDisk (u.length + 1) k τ) = edgeDisk (u ++ v).length k τ := fun k hk τ hτ => by
    have hm₁' : (2 : ℝ) ≤ (u.length + 1 : ℕ) := by exact_mod_cast hm₁
    have hk' : (k : ℝ) + 1 ≤ (u.length + 1 : ℕ) - 1 := by
      push_cast; rw [add_sub_cancel_right]; exact_mod_cast hk
    change mergeG hm₁ hm₂ _ = _
    rw [mergeA₁_edgeDisk hm₁ (by omega) hτ, squashUpD_polarD, mergeG_first hm₁ hm₂ (by omega) hτ,
      hm]
    · rfl
    · refine ⟨by have := hτ.1; apply div_nonneg <;> [positivity; linarith], ?_⟩
      rw [div_le_iff₀ (by linarith)]
      linarith [hτ.2]
  have hF₂ : ∀ l < v.length, ∀ τ ∈ Icc (0 : ℝ) 1,
      F₂ (edgeDisk (v.length + 1) l τ) = edgeDisk (u ++ v).length (u.length + l) τ :=
      fun l hl τ hτ => by
    have hm₂' : (2 : ℝ) ≤ (v.length + 1 : ℕ) := by exact_mod_cast hm₂
    have hl' : (l : ℝ) + 1 ≤ (v.length + 1 : ℕ) - 1 := by
      push_cast; rw [add_sub_cancel_right]; exact_mod_cast hl
    change mergeG hm₁ hm₂ _ = _
    rw [mergeA₂_edgeDisk hm₂ (by omega) hτ, squashDownD_polarD,
      mergeG_second hm₁ hm₂ (by omega) hτ, hm]
    · rfl
    · have h0 : (0 : ℝ) ≤ (l + τ) / (2 * (((v.length + 1 : ℕ) : ℝ) - 1)) := by
        have := hτ.1
        apply div_nonneg <;> [positivity; linarith]
      have h1 : (l + τ) / (2 * (((v.length + 1 : ℕ) : ℝ) - 1)) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by linarith)]
        linarith [hτ.2]
      constructor <;> linarith
  have hseam : ∀ τ ∈ Icc (0 : ℝ) 1, F₁ (edgeDisk (u.length + 1) u.length τ) =
      F₂ (edgeDisk (v.length + 1) v.length (1 - τ)) := fun τ hτ =>
    congrArg (mergeG hm₁ hm₂) (merge_seam hm₁ hm₂ hτ)
  let Φ : (Σ _ : Bool, Disk) → Σ _ : Unit, Disk := fun p => ⟨(), bif p.1 then F₁ p.2 else F₂ p.2⟩
  have hcont : Continuous Φ := by
    refine continuous_sigma fun i => ?_
    cases i
    · exact continuous_sigmaMk.comp ((mergeG hm₁ hm₂).continuous.comp
        (continuous_squashDownD.comp (mergeA₂ hm₂).continuous))
    · exact continuous_sigmaMk.comp ((mergeG hm₁ hm₂).continuous.comp
        (continuous_squashUpD.comp (mergeA₁ hm₁).continuous))
  have hsurj : Surjective Φ := by
    rintro ⟨⟨⟩, z⟩
    obtain ⟨y, rfl⟩ := (mergeG hm₁ hm₂).surjective z
    rcases le_total 0 (y : ℂ).im with him | him
    · obtain ⟨x, hx, hxy⟩ := exists_squashUp y.2 him
      refine ⟨⟨true, (mergeA₁ hm₁).symm ⟨x, hx⟩⟩, congrArg (Sigma.mk ()) ?_⟩
      change mergeG hm₁ hm₂ (squashUpD (mergeA₁ hm₁ ((mergeA₁ hm₁).symm ⟨x, hx⟩))) = _
      rw [Homeomorph.apply_symm_apply]
      exact congrArg _ (Subtype.ext hxy)
    · obtain ⟨x, hx, hxy⟩ := exists_squashDown y.2 him
      refine ⟨⟨false, (mergeA₂ hm₂).symm ⟨x, hx⟩⟩, congrArg (Sigma.mk ()) ?_⟩
      change mergeG hm₁ hm₂ (squashDownD (mergeA₂ hm₂ ((mergeA₂ hm₂).symm ⟨x, hx⟩))) = _
      rw [Homeomorph.apply_symm_apply]
      exact congrArg _ (Subtype.ext hxy)
  let w := pairWords (u ++ [(c, true)]) (v ++ [(c, false)])
  have hlen₁ : (w true).length = u.length + 1 := by simp [w]
  have hlen₂ : (w false).length = v.length + 1 := by simp [w]
  have hlast₁ : (w true)[u.length]? = some (c, true) := by simp [w]
  have hlast₂ : (w false)[v.length]? = some (c, false) := by simp [w]
  have hseamrel : ∀ x y, F₁ x = F₂ y → SidesRel w ⟨true, x⟩ ⟨false, y⟩ := fun x y hxy => by
    obtain ⟨τ, hτ, rfl, rfl⟩ := merge_seam_inv hm₁ hm₂ ((mergeG hm₁ hm₂).injective hxy)
    exact ⟨true, false, _, _, c, true, false, hlast₁, hlast₂, by simp, τ, hτ, by rw [hlen₁]; rfl,
      by rw [hlen₂]; rfl⟩
  have hsymm : ∀ p q, SidesRel w p q → SidesRel w q p := by
    rintro p q ⟨i, j, k, l, a, s, t, h1, h2, h3, τ, hτ, rfl, rfl⟩
    exact ⟨j, i, l, k, a, t, s, h2, h1, h3.symm, _, flipParam_mem hτ, rfl, by
      rw [Bool.xor_comm t s, flipParam_flipParam]⟩
  -- the sides of the two polygons other than the last ones
  have hside₁ : ∀ k a s, (w true)[k]? = some (a, s) → k < u.length ∧ u[k]? = some (a, s) ∨
      k = u.length ∧ a = c ∧ s = true := fun k a s h => by
    have hk := (List.getElem?_eq_some_iff.1 h).1
    rw [hlen₁] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · left
      refine ⟨hk, ?_⟩
      rwa [← List.getElem?_append_left (l₂ := [(c, true)]) hk]
    · right
      rw [hlast₁, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨rfl, h.1.symm, h.2.symm⟩
  have hside₂ : ∀ k a s, (w false)[k]? = some (a, s) → k < v.length ∧ v[k]? = some (a, s) ∨
      k = v.length ∧ a = c ∧ s = false := fun k a s h => by
    have hk := (List.getElem?_eq_some_iff.1 h).1
    rw [hlen₂] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · left
      refine ⟨hk, ?_⟩
      rwa [← List.getElem?_append_left (l₂ := [(c, false)]) hk]
    · right
      rw [hlast₂, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨rfl, h.1.symm, h.2.symm⟩
  let pos : Bool → ℕ → ℕ := fun i k => bif i then k else u.length + k
  -- a side with a letter other than `c`
  have hside : ∀ i k a s, (w i)[k]? = some (a, s) → a ≠ c →
      (u ++ v)[pos i k]? = some (a, s) ∧ ∀ τ ∈ Icc (0 : ℝ) 1,
        Φ ⟨i, edgeDisk (w i).length k τ⟩ = ⟨(), edgeDisk (u ++ v).length (pos i k) τ⟩ := by
    intro i k a s h ha
    cases i
    · rcases hside₂ k a s h with ⟨h1, h2⟩ | h1
      · refine ⟨?_, fun τ hτ => ?_⟩
        · change (u ++ v)[u.length + k]? = _
          rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, h2]
        · rw [hlen₂]
          exact congrArg (Sigma.mk ()) (hF₂ k h1 τ hτ)
      · exact absurd h1.2.1 ha
    · rcases hside₁ k a s h with ⟨h1, h2⟩ | h1
      · refine ⟨?_, fun τ hτ => ?_⟩
        · change (u ++ v)[k]? = _
          rw [List.getElem?_append_left h1, h2]
        · rw [hlen₁]
          exact congrArg (Sigma.mk ()) (hF₁ k h1 τ hτ)
      · exact absurd h1.2.1 ha
  -- every side of the merged polygon is of this kind
  have hback : ∀ n a s, (u ++ v)[n]? = some (a, s) →
      ∃ i k, pos i k = n ∧ (w i)[k]? = some (a, s) ∧ a ≠ c := by
    intro n a s h
    rcases lt_or_ge n u.length with hn | hn
    · rw [List.getElem?_append_left hn] at h
      refine ⟨true, n, rfl, ?_, hcu _ (List.mem_of_getElem? h)⟩
      change (u ++ [(c, true)])[n]? = _
      rw [List.getElem?_append_left hn, h]
    · rw [List.getElem?_append_right hn] at h
      refine ⟨false, n - u.length, ?_, ?_, hcv _ (List.mem_of_getElem? h)⟩
      · change u.length + (n - u.length) = n
        omega
      · change (v ++ [(c, false)])[n - u.length]? = _
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
  refine ⟨quotHomeomorphOfMap Φ (isQuotientMap_of_compact hcont hsurj) ?_ ?_ ?_⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ hxy
    have hxy' : (bif i then F₁ x else F₂ x) = bif j then F₁ y else F₂ y :=
      eq_of_heq (Sigma.mk.inj hxy).2
    cases i <;> cases j
    · rw [(mergeA₂ _).injective (injective_squashDownD ((mergeG _ _).injective hxy'))]
      exact .refl _
    · exact .rel _ _ (hsymm _ _ (hseamrel _ _ hxy'.symm))
    · exact .rel _ _ (hseamrel _ _ hxy')
    · rw [(mergeA₁ _).injective (injective_squashUpD ((mergeG _ _).injective hxy'))]
      exact .refl _
  · rintro p q ⟨i, j, k, l, a, s, t, h1, h2, h3, τ, hτ, rfl, rfl⟩
    by_cases ha : a = c
    · subst ha
      have h4 : ∀ i k s, (w i)[k]? = some (a, s) →
          i = s ∧ k = bif i then u.length else v.length := by
        intro i k s h
        cases i
        · rcases hside₂ k a s h with ⟨-, h5⟩ | ⟨h5, -, h6⟩
          · exact absurd rfl (hcv _ (List.mem_of_getElem? h5))
          · exact ⟨h6.symm, h5⟩
        · rcases hside₁ k a s h with ⟨-, h5⟩ | ⟨h5, -, h6⟩
          · exact absurd rfl (hcu _ (List.mem_of_getElem? h5))
          · exact ⟨h6.symm, h5⟩
      obtain ⟨rfl, rfl⟩ := h4 _ _ _ h1
      obtain ⟨rfl, rfl⟩ := h4 _ _ _ h2
      have h5 : Φ ⟨i, edgeDisk (w i).length (bif i then u.length else v.length) τ⟩ =
          Φ ⟨j, edgeDisk (w j).length (bif j then u.length else v.length)
            (flipParam (xor i j) τ)⟩ := by
        cases i <;> cases j
        · exact absurd rfl h3
        · rw [hlen₁, hlen₂]
          refine congrArg (Sigma.mk ()) ?_
          have := hseam (1 - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
          rw [sub_sub_cancel] at this
          exact this.symm
        · rw [hlen₁, hlen₂]
          exact congrArg (Sigma.mk ()) (hseam τ hτ)
        · exact absurd rfl h3
      rw [h5]
      exact .refl _
    · obtain ⟨h4, h5⟩ := hside i k a s h1 ha
      obtain ⟨h6, h7⟩ := hside j l a t h2 ha
      refine .rel _ _ ⟨(), (), pos i k, pos j l, a, s, t, h4, h6, fun h8 => ?_, τ, hτ, h5 τ hτ,
        h7 _ (flipParam_mem hτ)⟩
      have h9 := (Prod.mk.inj h8).2
      have h10 : ∀ i k s, (w i)[k]? = some (a, s) → i = true → k < u.length := by
        rintro i k s h rfl
        rcases hside₁ k a s h with h | h
        · exact h.1
        · exact absurd h.2.1 ha
      cases i <;> cases j
      · exact h3 (by rw [Nat.add_left_cancel h9])
      · have := h10 _ _ _ h2 rfl
        simp only [pos, Bool.cond_true, Bool.cond_false] at h9
        omega
      · have := h10 _ _ _ h1 rfl
        simp only [pos, Bool.cond_true, Bool.cond_false] at h9
        omega
      · exact h3 (by rw [show k = l from h9])
  · rintro p q ⟨⟨⟩, ⟨⟩, n, n', a, s, t, h1, h2, h3, τ, hτ, rfl, rfl⟩
    obtain ⟨i, k, rfl, h4, h5⟩ := hback n a s h1
    obtain ⟨j, l, rfl, h6, -⟩ := hback n' a t h2
    refine ⟨_, _, (hside i k a s h4 h5).2 τ hτ, (hside j l a t h6 h5).2 _ (flipParam_mem hτ),
      .rel _ _ ⟨i, j, k, l, a, s, t, h4, h6, ?_, τ, hτ, rfl, rfl⟩⟩
    rintro h7
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h7
    exact h3 rfl

/-- Two consecutive sides with the word `a a⁻¹` can be folded together. -/
theorem nonempty_homeomorph_cancel {u : List Letter} (hu : u ≠ []) {a : ℕ}
    (ha : ∀ x ∈ u, x.1 ≠ a) (s : Bool) :
    Nonempty (WordSpace (u ++ [(a, s), (a, !s)]) ≃ₜ WordSpace u) := by
  obtain ⟨F, f1, f2, f3, f4, f5⟩ := Word.exists_foldMap (List.length_pos_iff.2 hu)
  let w := single (u ++ [(a, s), (a, !s)])
  have hlen : (w ()).length = u.length + 2 := by simp [w]
  have h0 : (w ())[u.length]? = some (a, s) := by simp [w]
  have h1 : (w ())[u.length + 1]? = some (a, !s) := by
    change (u ++ [(a, s), (a, !s)])[u.length + 1]? = _
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    rfl
  have hside : ∀ k b t, (w ())[k]? = some (b, t) → k < u.length ∧ u[k]? = some (b, t) ∨
      b = a ∧ (k = u.length ∧ t = s ∨ k = u.length + 1 ∧ t = !s) := fun k b t h => by
    have hk := (List.getElem?_eq_some_iff.1 h).1
    rw [hlen] at hk
    rcases (show k < u.length ∨ k = u.length ∨ k = u.length + 1 by omega) with hk | rfl | rfl
    · left
      refine ⟨hk, ?_⟩
      rwa [← List.getElem?_append_left (l₂ := [(a, s), (a, !s)]) hk]
    · rw [h0, Option.some.injEq, Prod.mk.injEq] at h
      exact .inr ⟨h.1.symm, .inl ⟨rfl, h.2.symm⟩⟩
    · rw [h1, Option.some.injEq, Prod.mk.injEq] at h
      exact .inr ⟨h.1.symm, .inr ⟨rfl, h.2.symm⟩⟩
  have hrel : ∀ τ ∈ Icc (0 : ℝ) 1, SidesRel w ⟨(), edgeDisk (u.length + 2) u.length τ⟩
      ⟨(), edgeDisk (u.length + 2) (u.length + 1) (1 - τ)⟩ := fun τ hτ =>
    ⟨(), (), _, _, a, s, !s, h0, h1, by simp, τ, hτ, by rw [hlen], by
      rw [hlen, Bool.xor_not_self]; rfl⟩
  have hrel' : ∀ τ ∈ Icc (0 : ℝ) 1, SidesRel w
      ⟨(), edgeDisk (u.length + 2) (u.length + 1) (1 - τ)⟩
      ⟨(), edgeDisk (u.length + 2) u.length τ⟩ := fun τ hτ =>
    ⟨(), (), _, _, a, !s, s, h1, h0, by simp, 1 - τ, ⟨by linarith [hτ.2], by linarith [hτ.1]⟩,
      by rw [hlen], by rw [hlen, Bool.not_xor_self, flipParam_true, sub_sub_cancel]⟩
  let Φ : (Σ _ : Unit, Disk) → Σ _ : Unit, Disk := fun p => ⟨(), F p.2⟩
  refine ⟨quotHomeomorphOfMap Φ (isQuotientMap_of_compact
    (continuous_sigma fun _ => continuous_sigmaMk.comp f1) ?_) ?_ ?_ ?_⟩
  · rintro ⟨⟨⟩, z⟩
    obtain ⟨y, rfl⟩ := f2 z
    exact ⟨⟨(), y⟩, rfl⟩
  · rintro ⟨⟨⟩, x⟩ ⟨⟨⟩, y⟩ hxy
    rcases f5 x y (eq_of_heq (Sigma.mk.inj hxy).2) with rfl | ⟨τ, hτ, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact .refl _
    · exact .rel _ _ (hrel τ hτ)
    · exact .rel _ _ (hrel' τ hτ)
  · rintro p q ⟨⟨⟩, ⟨⟩, k, l, b, t, t', h2, h3, h4, τ, hτ, rfl, rfl⟩
    have h1τ : 1 - τ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    rcases hside k b t h2 with ⟨h5, h6⟩ | ⟨rfl, h5⟩
    · rcases hside l b t' h3 with ⟨h7, h8⟩ | ⟨rfl, -⟩
      · refine .rel _ _ ⟨(), (), k, l, b, t, t', h6, h8, h4, τ, hτ, ?_, ?_⟩
        · rw [hlen]
          exact congrArg (Sigma.mk ()) (f3 k h5 τ hτ)
        · rw [hlen]
          exact congrArg (Sigma.mk ()) (f3 l h7 _ (flipParam_mem hτ))
      · exact absurd rfl (ha _ (List.mem_of_getElem? h6))
    · rcases hside l b t' h3 with ⟨-, h8⟩ | ⟨-, h7⟩
      · exact absurd rfl (ha _ (List.mem_of_getElem? h8))
      · have h9 : Φ ⟨(), edgeDisk (w ()).length k τ⟩ =
            Φ ⟨(), edgeDisk (w ()).length l (flipParam (xor t t') τ)⟩ := by
          rw [hlen]
          refine congrArg (Sigma.mk ()) ?_
          rcases h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h7 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd rfl h4
          · rw [Bool.xor_not_self]
            exact f4 τ hτ
          · rw [Bool.not_xor_self, flipParam_true]
            have := f4 (1 - τ) h1τ
            rw [sub_sub_cancel] at this
            exact this.symm
          · exact absurd rfl h4
        rw [h9]
        exact .refl _
  · rintro p q ⟨⟨⟩, ⟨⟩, k, l, b, t, t', h2, h3, h4, τ, hτ, rfl, rfl⟩
    have hk := (List.getElem?_eq_some_iff.1 h2).1
    have hl := (List.getElem?_eq_some_iff.1 h3).1
    refine ⟨⟨(), edgeDisk (u.length + 2) k τ⟩,
      ⟨(), edgeDisk (u.length + 2) l (flipParam (xor t t') τ)⟩,
      congrArg (Sigma.mk ()) (f3 k hk τ hτ),
      congrArg (Sigma.mk ()) (f3 l hl _ (flipParam_mem hτ)),
      .rel _ _ ⟨(), (), k, l, b, t, t', ?_, ?_, h4, τ, hτ, by rw [hlen], by rw [hlen]⟩⟩
    · change (u ++ _)[k]? = _
      rw [List.getElem?_append_left hk, h2]
    · change (u ++ _)[l]? = _
      rw [List.getElem?_append_left hl, h3]

end TopComb.TriangulatedSurfaces
