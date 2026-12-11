module

public import TopComb.MW.Main.LMLMarkedFaceCenter

@[expose] public section

/-! # Transitivity on the complement of a coordinate subsphere -/

noncomputable section

open Set Metric TauCeti

namespace TopComb.MW.LML.MarkedFace

open UKCollar

private theorem swap_coordinates {n : ℕ} (i j : Fin n) :
    ∃ g : PLEquiv (crossSphere n) (crossSphere n),
      ∀ x : crossSphere n, (g.toHomeomorph x).val = fun k => x.val (Equiv.swap i j k) := by
  let σ := Equiv.swap i j
  let A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (σ k)
  have act (x : Fin n → ℝ) : A x = fun k => x (σ k) := rfl
  have pl := isPLOn_continuousAffineMap A.toContinuousAffineMap (crossSphere n)
  have map : MapsTo A (crossSphere n) (crossSphere n) := by
    intro x hx
    apply mem_crossSphere.2
    calc l1Norm (A x) = l1Norm x := Equiv.sum_comp σ fun k => |x k|
         _ = 1 := mem_crossSphere.1 hx
  have inv (x : Fin n → ℝ) : A (A x) = x := by funext k; simp [act,σ]
  exact ⟨PLEquiv.ofInverse A A pl pl map map (fun x _ => inv x) (fun x _ => inv x),fun _ => rfl⟩

private theorem flip_coordinate {n : ℕ} (j : Fin n) :
    ∃ g : PLEquiv (crossSphere n) (crossSphere n), ∀ x : crossSphere n, ∀ k,
      (g.toHomeomorph x).val k = if k=j then -x.val k else x.val k := by
  let f (x : Fin n → ℝ) (k : Fin n) := if k=j then -x k else x k
  have pl : TauCeti.IsPLOn f (crossSphere n) := by
    apply isPLOn_pi
    intro k
    have hk := isPLOn_continuousAffineMap (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).toContinuousAffineMap (crossSphere n)
    by_cases h : k=j
    · refine (isPLOn_neg hk).congr (fun x _ => ?_)
      change f x k = -x k; simp [f,h]
    · refine hk.congr (fun x _ => ?_)
      change f x k = x k; simp [f,h]
  have map : MapsTo f (crossSphere n) (crossSphere n) := by
    intro x hx
    apply mem_crossSphere.2
    calc l1Norm (f x) = l1Norm x := Finset.sum_congr rfl fun k _ => by by_cases h : k=j <;> simp [f,h]
         _ = 1 := mem_crossSphere.1 hx
  have inv (x : Fin n → ℝ) : f (f x) = x := by funext k; by_cases h : k=j <;> simp [f,h]
  exact ⟨PLEquiv.ofInverse f f pl pl map map (fun x _ => inv x) (fun x _ => inv x),fun _ _ => rfl⟩

private theorem orient_point {n l : ℕ} (p : crossSphere n) (hp : p.val ∉ coordSub n l)
    (j : Fin n) (hj : l ≤ j.val) :
    ∃ g : PLEquiv (crossSphere n) (crossSphere n), 0 < (g.toHomeomorph p).val j ∧
      ∀ x : crossSphere n, x.val ∈ coordSub n l → g.toHomeomorph x = x := by
  obtain ⟨i,hi,hn⟩ : ∃ i : Fin n, l ≤ i.val ∧ p.val i ≠ 0 := by
    by_contra! hn; exact hp hn
  obtain ⟨s,hs⟩ := swap_coordinates i j
  have sp : (s.toHomeomorph p).val j = p.val i := by rw [hs]; simp
  have sf (x : crossSphere n) (hx : x.val∈coordSub n l) : s.toHomeomorph x=x := by
    apply Subtype.ext; rw [hs]; funext k
    by_cases h1 : k=i
    · subst k; simp [hx i hi,hx j hj]
    by_cases h2 : k=j
    · subst k; simp [hx i hi,hx j hj]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  rcases lt_or_gt_of_ne hn with h|h
  · obtain ⟨r,hr⟩ := flip_coordinate j
    refine ⟨s.trans r,?_,fun x hx => ?_⟩
    · change 0 < (r.toHomeomorph (s.toHomeomorph p)).val j
      rw [hr,ite_eq_left rfl,sp]; exact neg_pos.2 h
    · change r.toHomeomorph (s.toHomeomorph x) = x
      rw [sf x hx]; apply Subtype.ext; funext k; rw [hr]
      by_cases hk : k=j
      · subst k; simp [hx j hj]
      · simp [hk]
  · exact ⟨s,sp ▸ h,sf⟩

/-- Any two points outside the coordinate subsphere are related by an ambient
PL homeomorphism fixing the coordinate subsphere pointwise. -/
theorem move_off_coordSub {m l : ℕ} (hl : l ≤ m+1) (p q : crossSphere (m+2))
    (hp : p.val ∉ coordSub (m+2) l) (hq : q.val ∉ coordSub (m+2) l) :
    ∃ g : PLEquiv (crossSphere (m+2)) (crossSphere (m+2)), g.toHomeomorph p = q ∧
      ∀ x : crossSphere (m+2), x.val∈coordSub (m+2) l → g.toHomeomorph x=x := by
  let j : Fin (m+2) := Fin.last (m+1)
  obtain ⟨a,ha,af⟩ := orient_point p hp j hl
  obtain ⟨b,hb,bf⟩ := orient_point q hq j hl
  obtain ⟨π,hπ⟩ := swap_coordinates (0:Fin (m+2)) j
  have pr (u : crossSphere (m+2)) : (π.toHomeomorph u).val 0 = u.val j := by rw [hπ]; simp
  obtain ⟨h,eq,fix⟩ := move_positive_hemisphere (π.toHomeomorph (a.toHomeomorph p)) (π.toHomeomorph (b.toHomeomorph q))
    (by rw [pr]; exact ha) (by rw [pr]; exact hb)
  refine ⟨a.trans (π.trans (h.trans (π.symm.trans b.symm))),?_,fun x hx => ?_⟩
  · change b.toHomeomorph.symm (π.toHomeomorph.symm (h.toHomeomorph (π.toHomeomorph (a.toHomeomorph p)))) = q
    rw [eq,Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
  · change b.toHomeomorph.symm (π.toHomeomorph.symm (h.toHomeomorph (π.toHomeomorph (a.toHomeomorph x)))) = x
    rw [af x hx,fix _ ((pr x).trans (hx j hl)),Homeomorph.symm_apply_apply]
    exact b.toHomeomorph.symm_apply_eq.2 (bf x hx).symm

end TopComb.MW.LML.MarkedFace
