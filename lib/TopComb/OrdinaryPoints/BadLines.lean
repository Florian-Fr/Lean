module

public import TopComb.OrdinaryPoints.AttachedVertices

/-!
# Lines with two ordinary vertices and no attached ones

Let `𝒱` be a sign system, i.e. an arrangement of pseudolines. A line `g` is called bad if exactly
two vertices on `g` are ordinary and no vertex is attached to `g`.

* `OrdinaryPoints.IsBad 𝒱 g s t`: the line `g` is bad, and its ordinary vertices are on `s` and `t`.
* `IsSignSystem.exists_triple`: on each side of `t`, the first vertex on `s` next to `g` is on
  exactly three lines, and their ends are consecutive points on `g`.
* `IsSignSystem.exists_line_before`, `IsSignSystem.exists_meet_same_side`: lemmas on the lines
  through the last vertex of a line, used in `TopComb.OrdinaryPoints.SquareLines`.
-/

@[expose] public section

namespace TopComb.OrdinaryPoints

variable {E : Type*} {𝒱 : Set (E → SignType)}

/-- The line `g` has exactly two ordinary vertices, on the lines `s` and `t`, and no attached
vertices. -/
structure IsBad (𝒱 : Set (E → SignType)) (g s t : E) : Prop where
  /-- The first ordinary vertex. -/
  left : IsSingle 𝒱 g s
  /-- The second ordinary vertex. -/
  right : IsSingle 𝒱 g t
  /-- The two vertices are different. -/
  ne : s ≠ t
  /-- There are no other ordinary vertices on `g`. -/
  eq_or_eq : ∀ i, IsSingle 𝒱 g i → i = s ∨ i = t
  /-- No vertex is attached to `g`. -/
  not_attached : ∀ X, ¬IsAttached 𝒱 g X

theorem IsBad.symm {g s t : E} (h : IsBad 𝒱 g s t) : IsBad 𝒱 g t s :=
  ⟨h.right, h.left, h.ne.symm, fun i hi => (h.eq_or_eq i hi).symm, h.not_attached⟩

namespace IsSignSystem

variable {e N X Y Z Z' : E → SignType} {g i j s t : E} {σ : SignType}

theorem isAttached_of_two (he : e ∈ 𝒱) (heg : e g = 1) (hij : i ≠ j) (hi : e i = 0) (hj : e j = 0)
    (h1 : ∀ m, e m = 0 → m = i ∨ m = j)
    (h2 : ∀ m, e m = 0 → ∃ Z ∈ 𝒱, Z m = 0 ∧ Z g = 0 ∧ Conf e Z) : IsAttached 𝒱 g e :=
  ⟨⟨he, i, j, hij, fun m => ⟨h1 m, by rintro (rfl | rfl) <;> assumption⟩⟩,
    by rw [heg]; exact one_ne_zero, h2⟩

/-- Every side of an ordinary line `s` of a bad line contains a vertex. -/
theorem exists_side_of_isBad [Finite E] (h : IsSignSystem 𝒱) (hb : IsBad 𝒱 g s t) (hσ : σ ≠ 0) :
    ∃ v ∈ 𝒱, v g = 1 ∧ v s = σ := by
  by_contra! hempty
  have key : ∀ N ∈ 𝒱, N g = 0 → N s = 0 → ∃ e ∈ 𝒱, e g = 1 ∧ e s = 0 ∧ e t = 0 ∧ Conf e N ∧
      ∃ m, m ≠ s ∧ m ≠ t ∧ e m = 0 := by
    intro N hN hNg hNs
    obtain ⟨e, he, h1, h2, h3, h4, h5⟩ := h.exists_end_of_empty hb.left.1 hσ hempty hN hNg hNs
    have h6 : ∀ i, i ≠ s → e i = 0 → ∃ m, m ≠ s ∧ m ≠ i ∧ e m = 0 := fun i hi hei => by
      by_contra! h6
      refine hb.not_attached e (isAttached_of_two he h1 hi.symm h2 hei (fun m hm => ?_)
        fun m hm => ?_)
      · by_contra! h7
        exact h6 m h7.1 h7.2 hm
      · by_cases hms : m = s
        · exact ⟨N, hN, hms ▸ hNs, hNg, h3⟩
        · exact h4 m hms hm
    obtain ⟨i, hi, hei⟩ := h.exists_ne he s
    obtain ⟨m, hm, hmi, hem⟩ := h6 i hi hei
    have h7 : e t = 0 := by
      rcases h5 i m hi hm hmi.symm hei hem with h7 | h7
      · exact (hb.eq_or_eq _ h7).resolve_left hi ▸ hei
      · exact (hb.eq_or_eq _ h7).resolve_left hm ▸ hem
    exact ⟨e, he, h1, h2, h7, h3, h6 t hb.ne.symm h7⟩
  obtain ⟨N, hN, hNg, hNs⟩ := h.exists_meet hb.left.1.symm
  obtain ⟨e, he, h1, h2, h3, h4, m, hm, hmt, hem⟩ := key N hN hNg hNs
  obtain ⟨e', he', h1', h2', h3', h4', -⟩ := key (-N) (h.neg_mem hN) (by simp [hNg]) (by simp [hNs])
  rw [h.eq_of_affine he he' hb.ne h1 h1' h2 h3 h2' h3'] at h4'
  rcases hb.eq_or_eq m (h.isSingle_of_conf_neg he hN h1 hNg h4 h4'
    (h.not_two_of_infinity he hN h1 hNg hm.symm h2 hem hNs)) with h5 | h5
  exacts [hm h5, hmt h5]

/-- **The triple vertices of a bad line.** Let `s` and `t` be the two ordinary lines of the bad line
`g`. On each side of `s` there is a vertex on exactly three lines `i`, `t`, `j`, which is the last
vertex on these three lines, and the end of `t` is between those of `i` and `j`. -/
theorem exists_triple [Finite E] (h : IsSignSystem 𝒱) (hb : IsBad 𝒱 g s t) (hσ : σ ≠ 0) :
    ∃ y i j P R T, y ∈ 𝒱 ∧ y g = 1 ∧ y s = σ ∧ i ≠ j ∧ (∀ e, y e = 0 ↔ e = i ∨ e = t ∨ e = j) ∧
      (P ∈ 𝒱 ∧ P g = 0 ∧ P i = 0 ∧ P s = σ ∧ Conf y P ∧ P t = 1) ∧
      (R ∈ 𝒱 ∧ R g = 0 ∧ R j = 0 ∧ R s = σ ∧ Conf y R ∧ R t = -1) ∧
      T ∈ 𝒱 ∧ T g = 0 ∧ T t = 0 ∧ T s = σ ∧ Conf y T := by
  obtain ⟨v, hv, h1, h2⟩ := h.exists_side_of_isBad hb hσ
  obtain ⟨N, hN, hNg, hNs⟩ := h.exists_meet hb.left.1.symm
  obtain ⟨Z, w, hr⟩ := h.exists_rays hb.left.1 hσ hN hNg hNs
  obtain ⟨i₀, hi₀⟩ := hr.exists_isStart hv h1 h2
  obtain ⟨i₁, hi, -, hi'⟩ := hr.exists_free hi₀
  obtain ⟨y, rfl⟩ : ∃ y, y = w i₁ := ⟨_, rfl⟩
  have hy := hr.w_mem hi.1
  have h3 := hr.w_g hi.1
  have h4 := hi.2.1
  have hfree : ∀ j, w i₁ j = 0 → N j ≠ 0 ∧ Conf (w i₁) (Z j) := fun j hj => by
    have h5 : N j ≠ 0 := fun h5 => by
      rcases hb.left.2 N hN hNg hNs j h5 with rfl | rfl
      · rw [h3] at hj
        exact one_ne_zero hj
      · exact hσ (h4.symm.trans hj)
    exact ⟨h5, hi' j h5 hj ▸ hr.conf h5⟩
  have hsingle : ∀ m, w i₁ m = 0 → IsSingle 𝒱 g m → m = t := fun m hm hm' =>
    (hb.eq_or_eq m hm').resolve_left fun h5 => hσ (by rw [← h4, ← h5, hm])
  have ht : w i₁ t = 0 := by
    obtain ⟨m, hm, hm'⟩ := (hr.isAttached_or hy h3 hfree).resolve_left (hb.not_attached _)
    exact hsingle m hm hm' ▸ hm
  obtain ⟨i, hit, hwi⟩ := h.exists_ne hy t
  obtain ⟨j, hjt, hji, hwj⟩ : ∃ j, j ≠ t ∧ j ≠ i ∧ w i₁ j = 0 := by
    by_contra! hcon
    refine hb.not_attached _ (isAttached_of_two hy h3 hit.symm ht hwi (fun m hm => ?_) fun m hm =>
      ⟨Z m, hr.Z_mem (hfree m hm).1, hr.Z_self (hfree m hm).1, hr.Z_g (hfree m hm).1,
        (hfree m hm).2⟩)
    by_contra! h7
    exact hcon m h7.1 h7.2 hm
  have key : ∀ i j, i ≠ t → j ≠ t → i ≠ j → w i₁ i = 0 → w i₁ j = 0 →
      Z i t ≠ 0 ∧ Z j t = -Z i t := by
    intro i j hi hj hij hwi hwj
    rcases hr.exists_middle hy h3 hfree hwi hwj ht hij hi hj with h5 | h5 | h5
    · exact (hi (hsingle i hwi h5.1)).elim
    · exact (hj (hsingle j hwj h5.1)).elim
    · exact h5.2
  have hzero : ∀ e, w i₁ e = 0 ↔ e = i ∨ e = t ∨ e = j := fun e => by
    refine ⟨fun he => ?_, by rintro (rfl | rfl | rfl) <;> assumption⟩
    by_contra! hne
    have h5 := key i j hit hjt hji.symm hwi hwj
    have h6 := key i e hit hne.2.1 hne.1.symm hwi he
    have h7 := key j e hjt hne.2.1 hne.2.2.symm hwj he
    signs
  have hZ : ∀ m, w i₁ m = 0 → Z m ∈ 𝒱 ∧ Z m g = 0 ∧ Z m m = 0 ∧ Z m s = σ ∧ Conf (w i₁) (Z m) :=
    fun m hm => ⟨hr.Z_mem (hfree m hm).1, hr.Z_g (hfree m hm).1, hr.Z_self (hfree m hm).1,
      hr.Z_a (hfree m hm).1, (hfree m hm).2⟩
  obtain ⟨p1, p2, p3, p4, p5⟩ := hZ i hwi
  obtain ⟨r1, r2, r3, r4, r5⟩ := hZ j hwj
  have h5 := key i j hit hjt hji.symm hwi hwj
  rcases sign_eq_or_eq_neg (s := 1) (by decide) h5.1 with h6 | h6
  · exact ⟨w i₁, i, j, Z i, Z j, Z t, hy, h3, h4, hji.symm, hzero, ⟨p1, p2, p3, p4, p5, h6⟩,
      ⟨r1, r2, r3, r4, r5, by rw [h5.2, h6]⟩, hZ t ht⟩
  · exact ⟨w i₁, j, i, Z j, Z i, Z t, hy, h3, h4, hji, fun e => (hzero e).trans (by tauto),
      ⟨r1, r2, r3, r4, r5, by rw [h5.2, h6, neg_neg]⟩, ⟨p1, p2, p3, p4, p5, h6⟩, hZ t ht⟩

/-- **The next vertex on a line is unique.** If no line separates `X` from the vertices `Z`, `Z'` of
the line `i`, and both are on the same side of another line `j` through `X`, then `Z = Z'`. -/
theorem next_unique (h : IsSignSystem 𝒱) (hX : X ∈ 𝒱) (hZ : Z ∈ 𝒱) (hZ' : Z' ∈ 𝒱) (hij : i ≠ j)
    (h1 : X i = 0) (h2 : Z i = 0) (h3 : Z' i = 0) (h4 : X j = 0) (h5 : Z j ≠ 0) (h6 : Z' j = Z j)
    (h7 : Conf X Z) (h8 : Conf X Z') : Z' = Z := by
  by_contra hne
  obtain ⟨m, hm, h9⟩ := h.exists_ne hZ i
  obtain ⟨V, hV, h10, h11, h12⟩ := h.elim (f := j) hZ (h.neg_mem hZ') h2 (by simp [h3]) h5
    (by simp [h6]) fun h10 => hne (neg_injective h10)
  have h13 : X m ≠ 0 := fun h13 => by
    rcases h.eq_or_eq_neg hX hZ hm.symm h1 h13 h2 h9 with rfl | rfl
    · exact h5 h4
    · exact h5 (by simp [h4])
  have h14 : Z' m ≠ 0 := fun h14 => hne (h.eq_of_sign hZ hZ' hm.symm h2 h9 h3 h14 h5 h6)
  obtain ⟨m', hm', h15⟩ := h.exists_ne hZ' i
  have h16 : X m' ≠ 0 := fun h16 => by
    rcases h.eq_or_eq_neg hX hZ' hm'.symm h1 h16 h3 h15 with rfl | rfl
    · exact h5 (h6 ▸ h4)
    · exact h5 (by rw [← h6]; simp [h4])
  have h17 : Z m' ≠ 0 := fun h17 =>
    hne (h.eq_of_sign hZ hZ' hm'.symm h2 h17 h3 h15 h5 h6)
  have a1 := h7 m
  have a2 := h7 m'
  have a3 := h8 m
  have a4 := h8 m'
  have a5 := h12 m
  have a6 := h12 m'
  simp only [Pi.neg_apply] at a5 a6
  rcases h.eq_or_eq_neg hX hV hij h1 h4 h10 h11 with rfl | rfl
  · signs
  · simp only [Pi.neg_apply] at a5 a6
    signs

/-- Let `y` be a vertex of the affine part on the line `i` such that no line separates `y` from the
end `D` of `i`. Every other vertex `X` of `i` is on the other side of `y`. -/
theorem sign_of_last (h : IsSignSystem 𝒱) {y D : E → SignType} (hy : y ∈ 𝒱) (hD : D ∈ 𝒱)
    (hX : X ∈ 𝒱) (h1 : y i = 0) (h2 : D i = 0) (h3 : X i = 0) (h4 : y g = 1) (h5 : D g = 0)
    (h6 : X g = 1) (hc : Conf y D) (hne : X ≠ y) {e : E} (he : y e = 0) : X e = -D e := by
  have hig : i ≠ g := by
    rintro rfl
    exact one_ne_zero (h4.symm.trans h1)
  obtain ⟨U, hU, h7, h8, h9⟩ := h.exists_direction (g := g) hy hX h1 h3 one_ne_zero h4 h6 hne
  have h10 := h9 e
  rcases h.eq_or_eq_neg hD hU hig h2 h5 h7 h8 with rfl | rfl
  · exfalso
    obtain ⟨m, hm, h11⟩ := h.exists_ne hX i
    have h12 : y m ≠ 0 := fun h12 => hne (h.eq_of_affine hy hX hm.symm h4 h6 h1 h12 h3 h11)
    have h13 := h9 m
    have h14 := hc m
    signs
  · rw [Pi.neg_apply] at h10
    signs

/-- **A line that ends before.** Let `g` be a bad line with the ordinary lines `s` and `t`, and let
`N` be an end of `t`. Let `e` be the last vertex on the line `p` towards the end `U`, where `U` is
on the same side of `s` as `N`. Then `t` passes through `e`, or another line through `e` whose end
is on the other side of `U` than `N`. -/
theorem exists_line_before [Finite E] (h : IsSignSystem 𝒱) (hb : IsBad 𝒱 g s t) {U : E → SignType}
    {p : E} (hN : N ∈ 𝒱) (hNg : N g = 0) (hNt : N t = 0) (hNs : N s ≠ 0) (hU : U ∈ 𝒱)
    (hUg : U g = 0) (hUt : U t ≠ 0) (hUp : U p = 0) (hpg : p ≠ g) (hUs : U s = N s) (he : e ∈ 𝒱)
    (hep : e p = 0) (heg : e g = 1) (hc : Conf e U) :
    ∃ m, m ≠ p ∧ e m = 0 ∧ (m = t ∨ (N m ≠ 0 ∧ U m = N m)) := by
  have hNp : N p ≠ 0 := fun h1 => by
    rcases h.eq_or_eq_neg hU hN hpg hUp hUg h1 hNg with rfl | rfl
    · exact hUt hNt
    · exact hUt (sign_eq_zero_of_neg hNt)
  by_cases het : e t = 0
  · exact ⟨t, fun h1 => hNp (h1 ▸ hNt), het, Or.inl rfl⟩
  by_contra! hcon
  have het' : e t = U t := by
    have := hc t
    signs
  obtain ⟨Z, w, hr⟩ := h.exists_rays hb.right.1 hUt hN hNg hNt
  have h1 : Z p = U := h.eq_of_sign (g := t) hU (hr.Z_mem hNp) hpg hUp hUg (hr.Z_self hNp)
    (hr.Z_g hNp) hUt (hr.Z_a hNp)
  have h2 : w p = e := h.last_unique (g := g) he (hr.w_mem hNp) hU hep (hr.w_self hNp) hUp
    one_ne_zero heg (hr.w_g hNp) hUg hc (h1 ▸ hr.conf hNp)
  have h3 : Rays.IsStart t (U t) N Z w p := by
    refine ⟨hNp, h2 ▸ het', fun j hj hj' hjp => (hr.before_or hNp hj hjp.symm).resolve_right
      fun h4 => ?_⟩
    rw [h2] at hj'
    have h5 := (hr.before_signs h4 he heg hj' hep).2
    exact (hcon j hjp hj').2 hj (h1 ▸ h5)
  obtain ⟨i, hi, hi', hfree⟩ := hr.exists_free h3
  have h4 := hr.w_g hi.1
  have h5 := hi.2.1
  obtain ⟨m, hm, hm'⟩ := (hr.isAttached_or (hr.w_mem hi.1) h4 fun j hj => by
    have h6 : N j ≠ 0 := fun h6 => by
      rcases hb.right.2 N hN hNg hNt j h6 with rfl | rfl
      · exact one_ne_zero (h4.symm.trans hj)
      · exact hUt (h5.symm.trans hj)
    exact ⟨h6, hfree j h6 hj ▸ hr.conf h6⟩).resolve_left (hb.not_attached _)
  rcases hb.eq_or_eq m hm' with rfl | rfl
  · have h6 : m = p ∨ Rays.Before N Z w p m := by
      by_cases hmi : m = i
      · exact hmi ▸ hi'
      · have h7 := hi.2.2 m hNs hm hmi
        exact Or.inr (hi'.elim (fun h8 => h8 ▸ h7) fun h8 => hr.before_trans h8 h7)
    rcases h6 with rfl | h6
    · exact hNs (hUs ▸ hUp)
    · have h7 := h6.endSign_symm hr
      rw [Rays.endSign, h1, ite_eq_right (hUs ▸ hNs), hUs] at h7
      exact hNs (sign_eq_zero_of_eq_neg h7)
  · exact hUt (h5.symm.trans hm)

/-- A vertex `V` on the line `i` on the same side of `s` as `X`, if a line `m` separates the end `Z`
of `i` from `V`. -/
theorem exists_meet_same_side (h : IsSignSystem 𝒱) {m : E} (hX : X ∈ 𝒱) (hZ : Z ∈ 𝒱) (him : i ≠ m)
    (h1 : X i = 0) (h2 : X g = 1) (h3 : X s = σ) (hσ : σ ≠ 0) (h4 : X m = 0 ∨ X m = Z m)
    (h5 : Z i = 0) (h6 : Z g = 0) (h7 : Z s = -σ) (h8 : Z m ≠ 0) :
    ∃ V ∈ 𝒱, V i = 0 ∧ V m = 0 ∧ V g = 1 ∧ V s = σ := by
  rcases h4 with h4 | h4
  · exact ⟨X, hX, h1, h4, h2, h3⟩
  have hig : i ≠ g := by
    rintro rfl
    exact one_ne_zero (h2.symm.trans h1)
  obtain ⟨V, hV, h9, h10, h11⟩ := h.exists_meet_sign (g := g) him one_ne_zero
    fun Y hY h9 h10 h11 => by
    rcases h.eq_or_eq_neg hZ hY hig h5 h6 h9 h11 with rfl | rfl
    · exact h8 h10
    · exact h8 (sign_eq_zero_of_neg h10)
  refine ⟨V, hV, h9, h10, h11, ?_⟩
  obtain ⟨U, hU, h12, h13, h14⟩ := h.exists_direction (g := g) hX hV h1 h9 one_ne_zero h2 h11 (by
    rintro rfl
    exact h8 (h4 ▸ h10))
  have h15 := h14 m
  have h16 := h14 s
  rcases h.eq_or_eq_neg hZ hU hig h5 h6 h12 h13 with rfl | rfl
  · signs
  · simp only [Pi.neg_apply] at h15 h16
    signs

end IsSignSystem

end TopComb.OrdinaryPoints
