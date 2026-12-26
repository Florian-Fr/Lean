module

public import TopComb.OrdinaryPoints.BadLines

/-!
# Two bad lines with a common ordinary vertex

Let `𝒱` be a sign system, i.e. an arrangement of pseudolines. A line is bad if exactly two vertices
on it are ordinary and no vertex is attached to it (`TopComb.OrdinaryPoints.IsBad`).

* `IsSignSystem.card_eq_seven_of_isBad`: **if two bad lines meet in an ordinary vertex, then there
  are seven lines.** In this case the arrangement is that of L. M. Kelly and W. O. J. Moser with
  seven lines and three ordinary vertices.

This is the observation that J. Csima and E. T. Sawyer (1993) added to the results of Kelly and
Moser.

**Proof.** Let `Q` be the common vertex of the bad lines `g` and `s`. The four regions at `Q` are
triangles, and their sides opposite to `Q` are on four lines `k`, `l`, `k'`, `l'`
(`OrdinaryPoints.Square`, `IsSignSystem.exists_square`). Let `A` be the common vertex of `k'` and
`l`, and `B` that of `k` and `l'`. The last vertices on `k'` and `l'` show that no other line
separates `A` from a certain region at `Q`, or no other line separates `B` from this region
(`OrdinaryPoints.Square.key`). By the symmetries `Square.reflect` and `Square.swap` this holds for
each of the four regions. Hence all other lines pass through `A` or all pass through `B`. As `g` has
only two ordinary vertices, there is only one other line.
-/

@[expose] public section

namespace TopComb.OrdinaryPoints

variable {E : Type*} {𝒱 : Set (E → SignType)}

/-- The quadrilateral around the common vertex `Q` of the lines `g` and `s`. If `g` is the line at
infinity, then `y` and `y'` are the last vertices on `s`, and `U`, `D` are the points at infinity
next to `Q`. The line `k` contains `y`, `U`, the line `l` contains `y`, `D`, the line `k'` contains
`y'`, `U`, and the line `l'` contains `y'`, `D`. -/
structure Square (𝒱 : Set (E → SignType)) (g s k l k' l' : E) (Q U D y y' : E → SignType) :
    Prop where
  /-- The vertex on `g` and `s`. -/
  Q_mem : Q ∈ 𝒱
  /-- The last vertex on `s`. -/
  y_mem : y ∈ 𝒱
  /-- The last vertex on `s` in the other direction. -/
  y'_mem : y' ∈ 𝒱
  /-- The vertex on `g` next to `Q`. -/
  U_mem : U ∈ 𝒱
  /-- The vertex on `g` next to `Q` on the other side. -/
  D_mem : D ∈ 𝒱
  /-- The four sides are different lines. -/
  ne : k ≠ l ∧ k ≠ k' ∧ k ≠ l' ∧ l ≠ k' ∧ l ≠ l' ∧ k' ≠ l'
  /-- The lines through `Q`. -/
  Q_zero : ∀ e, Q e = 0 ↔ e = g ∨ e = s
  /-- The lines through `y`. -/
  y_zero : ∀ e, y e = 0 ↔ e = k ∨ e = s ∨ e = l
  /-- The lines through `y'`. -/
  y'_zero : ∀ e, y' e = 0 ↔ e = k' ∨ e = s ∨ e = l'
  /-- The lines through `U`. -/
  U_zero : ∀ e, U e = 0 ↔ e = k ∨ e = g ∨ e = k'
  /-- The lines through `D`. -/
  D_zero : ∀ e, D e = 0 ↔ e = l ∨ e = g ∨ e = l'
  /-- The sign of `y`. -/
  y_g : y g = 1
  /-- The sign of `y'`. -/
  y'_g : y' g = 1
  /-- The sign of `U`. -/
  U_s : U s = 1
  /-- The sign of `D`. -/
  D_s : D s = -1
  /-- The vertices `Q` and `U` are neighbours. -/
  QU : Conf Q U
  /-- The vertices `Q` and `D` are neighbours. -/
  QD : Conf Q D
  /-- The vertices `Q` and `y` are neighbours. -/
  Qy : Conf Q y
  /-- The vertices `-Q` and `y'` are neighbours. -/
  Qy' : Conf (-Q) y'
  /-- The vertices `y` and `U` are neighbours. -/
  yU : Conf y U
  /-- The vertices `y` and `D` are neighbours. -/
  yD : Conf y D
  /-- The vertices `y'` and `-U` are neighbours. -/
  y'U : Conf y' (-U)
  /-- The vertices `y'` and `-D` are neighbours. -/
  y'D : Conf y' (-D)

namespace Square

variable {g s k l k' l' : E} {Q U D y y' : E → SignType}

/-- The reflection that exchanges the two ends of `s`. -/
theorem reflect (h : IsSignSystem 𝒱) (q : Square 𝒱 g s k l k' l' Q U D y y') :
    Square 𝒱 g s l' k' l k (-Q) (-D) (-U) y' y where
  Q_mem := h.neg_mem q.Q_mem
  y_mem := q.y'_mem
  y'_mem := q.y_mem
  U_mem := h.neg_mem q.D_mem
  D_mem := h.neg_mem q.U_mem
  ne := by have := q.ne; grind
  Q_zero e := by rw [← q.Q_zero, Pi.neg_apply]; signs
  y_zero e := (q.y'_zero e).trans (by tauto)
  y'_zero e := (q.y_zero e).trans (by tauto)
  U_zero e := by
    have := q.D_zero e
    rw [Pi.neg_apply, show (-D e = 0 ↔ D e = 0) from by signs, this]
    tauto
  D_zero e := by
    have := q.U_zero e
    rw [Pi.neg_apply, show (-U e = 0 ↔ U e = 0) from by signs, this]
    tauto
  y_g := q.y'_g
  y'_g := q.y_g
  U_s := by rw [Pi.neg_apply, q.D_s, neg_neg]
  D_s := by rw [Pi.neg_apply, q.U_s]
  QU := q.QD.neg
  QD := q.QU.neg
  Qy := q.Qy'
  Qy' := by rw [neg_neg]; exact q.Qy
  yU := q.y'D
  yD := q.y'U
  y'U := by rw [neg_neg]; exact q.yD
  y'D := by rw [neg_neg]; exact q.yU

/-- The symmetry that exchanges `g` and `s`. -/
theorem swap (h : IsSignSystem 𝒱) (q : Square 𝒱 g s k l k' l' Q U D y y') :
    Square 𝒱 s g k k' l l' Q y (-y') U (-D) where
  Q_mem := q.Q_mem
  y_mem := q.U_mem
  y'_mem := h.neg_mem q.D_mem
  U_mem := q.y_mem
  D_mem := h.neg_mem q.y'_mem
  ne := by have := q.ne; grind
  Q_zero e := (q.Q_zero e).trans or_comm
  y_zero := q.U_zero
  y'_zero e := by rw [← q.D_zero, Pi.neg_apply]; signs
  U_zero := q.y_zero
  D_zero e := by rw [← q.y'_zero, Pi.neg_apply]; signs
  y_g := q.U_s
  y'_g := by rw [Pi.neg_apply, q.D_s, neg_neg]
  U_s := q.y_g
  D_s := by rw [Pi.neg_apply, q.y'_g]
  QU := q.Qy
  QD := by simpa using q.Qy'.neg
  Qy := q.QU
  Qy' := q.QD.neg
  yU := q.yU.symm
  yD := by simpa using q.y'U.neg.symm
  y'U := q.yD.symm.neg
  y'D := by simpa using q.y'D.symm

/-- A line that is not one of the six lines of the configuration. -/
def Out (g s k l k' l' m : E) : Prop :=
  m ≠ g ∧ m ≠ s ∧ m ≠ k ∧ m ≠ l ∧ m ≠ k' ∧ m ≠ l'

variable (q : Square 𝒱 g s k l k' l' Q U D y y')

include q

/-- The six lines are different. -/
theorem lines_ne : g ≠ s ∧ g ≠ k ∧ g ≠ l ∧ g ≠ k' ∧ g ≠ l' ∧ s ≠ k ∧ s ≠ l ∧
    s ≠ k' ∧ s ≠ l' ∧ k ≠ l ∧ k ≠ k' ∧ k ≠ l' ∧ l ≠ k' ∧ l ≠ l' ∧ k' ≠ l' := by
  have a1 := q.y_g
  have a2 := q.y'_g
  have a3 := q.U_s
  have a4 := q.D_s
  have b1 := q.y_zero
  have b2 := q.y'_zero
  have b3 := q.U_zero
  have b4 := q.D_zero
  have h1 : (1 : SignType) ≠ 0 := by decide
  have h2 : (-1 : SignType) ≠ 0 := by decide
  have hgs : g ≠ s := by
    rintro rfl
    exact h1 (a1.symm.trans ((b1 _).2 (by simp)))
  have hsk : s ≠ k := by
    rintro rfl
    exact h1 (a3.symm.trans ((b3 _).2 (by simp)))
  have hsk' : s ≠ k' := by
    rintro rfl
    exact h1 (a3.symm.trans ((b3 _).2 (by simp)))
  have hsl : s ≠ l := by
    rintro rfl
    exact h2 (a4.symm.trans ((b4 _).2 (by simp)))
  have hsl' : s ≠ l' := by
    rintro rfl
    exact h2 (a4.symm.trans ((b4 _).2 (by simp)))
  have hgk : g ≠ k := by
    rintro rfl
    exact h1 (a1.symm.trans ((b1 _).2 (by simp)))
  have hgl : g ≠ l := by
    rintro rfl
    exact h1 (a1.symm.trans ((b1 _).2 (by simp)))
  have hgk' : g ≠ k' := by
    rintro rfl
    exact h1 (a2.symm.trans ((b2 _).2 (by simp)))
  have hgl' : g ≠ l' := by
    rintro rfl
    exact h1 (a2.symm.trans ((b2 _).2 (by simp)))
  have := q.ne
  grind

/-- The lines through the vertices of the configuration. -/
theorem zeros : (Q g = 0 ∧ Q s = 0) ∧ (y k = 0 ∧ y s = 0 ∧ y l = 0) ∧
    (y' k' = 0 ∧ y' s = 0 ∧ y' l' = 0) ∧ (U k = 0 ∧ U g = 0 ∧ U k' = 0) ∧
    (D l = 0 ∧ D g = 0 ∧ D l' = 0) := by
  simp [q.Q_zero, q.y_zero, q.y'_zero, q.U_zero, q.D_zero]

/-- The signs at the four sides of the configuration. -/
theorem signs_sides : (U l ≠ 0 ∧ U l' ≠ 0 ∧ D k ≠ 0 ∧ D k' ≠ 0) ∧
    (y k' = D k' ∧ y l' = U l') ∧ (y' k = -D k ∧ y' l = -U l) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ := q.lines_ne
  have a1 : U l ≠ 0 := fun h => by have := (q.U_zero l).1 h; tauto
  have a2 : U l' ≠ 0 := fun h => by have := (q.U_zero l').1 h; tauto
  have a3 : D k ≠ 0 := fun h => by have := (q.D_zero k).1 h; tauto
  have a4 : D k' ≠ 0 := fun h => by have := (q.D_zero k').1 h; tauto
  have a5 : y k' ≠ 0 := fun h => by have := (q.y_zero k').1 h; tauto
  have a6 : y l' ≠ 0 := fun h => by have := (q.y_zero l').1 h; tauto
  have a7 : y' k ≠ 0 := fun h => by have := (q.y'_zero k).1 h; tauto
  have a8 : y' l ≠ 0 := fun h => by have := (q.y'_zero l).1 h; tauto
  have b1 := q.yD k'
  have b2 := q.yU l'
  have b3 := q.y'D k
  have b4 := q.y'U l
  rw [Pi.neg_apply] at b3 b4
  refine ⟨⟨a1, a2, a3, a4⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · clear b2 b3 b4; signs
  · clear b1 b3 b4; signs
  · clear b1 b2 b4; signs
  · clear b1 b2 b3; signs

/-- The signs at the other lines. -/
theorem signs_out {m : E} (hm : Out g s k l k' l' m) : Q m ≠ 0 ∧ U m = Q m ∧ D m = Q m ∧
    y m = Q m ∧ y' m = -Q m := by
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hm
  have d1 : Q m ≠ 0 := fun h => by have := (q.Q_zero m).1 h; tauto
  have d2 : y m ≠ 0 := fun h => by have := (q.y_zero m).1 h; tauto
  have d3 : y' m ≠ 0 := fun h => by have := (q.y'_zero m).1 h; tauto
  have d4 : U m ≠ 0 := fun h => by have := (q.U_zero m).1 h; tauto
  have d5 : D m ≠ 0 := fun h => by have := (q.D_zero m).1 h; tauto
  have c1 := q.QU m
  have c2 := q.QD m
  have c3 := q.Qy m
  have c4 := q.Qy' m
  rw [Pi.neg_apply] at c4
  refine ⟨d1, ?_, ?_, ?_, ?_⟩ <;> signs

/-- The line through the other ordinary vertex of `g` is not one of the six lines. -/
theorem out_of_isSingle {t : E} (ht : IsSingle 𝒱 g t) (hst : s ≠ t) : Out g s k l k' l' t := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ := q.lines_ne
  obtain ⟨-, -, -, ⟨hUk, hUg, hUk'⟩, hDl, hDg, hDl'⟩ := q.zeros
  refine ⟨ht.1, hst.symm, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · rcases ht.2 U q.U_mem hUg hUk k' hUk' with h1 | h1
    exacts [n4 h1.symm, n11 h1.symm]
  · rcases ht.2 D q.D_mem hDg hDl l' hDl' with h1 | h1
    exacts [n5 h1.symm, n14 h1.symm]
  · rcases ht.2 U q.U_mem hUg hUk' k hUk with h1 | h1
    exacts [n2 h1.symm, n11 h1]
  · rcases ht.2 D q.D_mem hDg hDl' l hDl with h1 | h1
    exacts [n3 h1.symm, n14 h1]

/-- **The last vertices on two sides.** The last vertex `e` on `k'` before `U` is above `s`, and the
last vertex `e'` on `l'` before `D` is below `s`. -/
theorem exists_last_sides [Finite E] (h : IsSignSystem 𝒱) {t : E}
    (ht : Out g s k l k' l' t) : ∃ e ∈ 𝒱, ∃ e' ∈ 𝒱, (e k' = 0 ∧ e g = 1 ∧ Conf e U) ∧
      (e' l' = 0 ∧ e' g = 1 ∧ Conf e' D) ∧ (e s = 1 ∧ e l' = U l' ∧ e k ≠ 0) ∧
      (e' s = -1 ∧ e' k' = D k' ∧ e' l = -U l) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ := q.lines_ne
  obtain ⟨-, -, ⟨hy'k, hy's, hy'l⟩, ⟨hUk, hUg, hUk'⟩, hDl, hDg, hDl'⟩ := q.zeros
  obtain ⟨⟨a1, a2, a3, a4⟩, -, -, a5⟩ := q.signs_sides
  obtain ⟨t1, t2, t3, t4, t5⟩ := q.signs_out ht
  have hUs := q.U_s
  have hDs := q.D_s
  obtain ⟨e, he, hek, heg, hec, -⟩ := h.exists_last (g := g) one_ne_zero q.U_mem hUk' hUg y'
    q.y'_mem hy'k q.y'_g
  obtain ⟨e', he', hel', heg', hec', -⟩ := h.exists_last (g := g) one_ne_zero q.D_mem hDl' hDg y'
    q.y'_mem hy'l q.y'_g
  have hey : e ≠ y' := fun h1 => by
    have := hec t
    rw [h1, t5, t2] at this
    clear * - this t1
    signs
  have hey' : e' ≠ y' := fun h1 => by
    have := hec' t
    rw [h1, t5, t3] at this
    clear * - this t1
    signs
  have key : ∀ {x z : SignType}, SignConf x z → x ≠ 0 → z ≠ 0 → x = z := fun h1 h2 h3 =>
    (h1.resolve_left h2).resolve_left h3
  refine ⟨e, he, e', he', ⟨hek, heg, hec⟩, ⟨hel', heg', hec'⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [← hUs]
    exact key (hec s) (fun h1 =>
      hey (h.eq_of_affine q.y'_mem he n8 q.y'_g heg hy's hy'k h1 hek)) (hUs ▸ one_ne_zero)
  · exact key (hec l') (fun h1 =>
      hey (h.eq_of_affine q.y'_mem he n15 q.y'_g heg hy'k hy'l hek h1)) a2
  · exact fun hk => h.not_two_of_infinity he q.U_mem heg hUg n11.symm hek hk hUk' hUk
  · rw [← hDs]
    exact key (hec' s) (fun h1 =>
      hey' (h.eq_of_affine q.y'_mem he' n9 q.y'_g heg' hy's hy'l h1 hel')) (hDs ▸ by decide)
  · exact key (hec' k') (fun h1 =>
      hey' (h.eq_of_affine q.y'_mem he' n15 q.y'_g heg' hy'k hy'l h1 hel')) a4
  · rw [← a5]
    exact h.eq_of_parallel (g := g) q.y'_mem he' q.D_mem hy'l hel' hDl' one_ne_zero q.y'_g heg'
      hDg hDl

omit q in
/-- **Two lines do not meet twice.** Let `N` be the end of the line `t` above `s`. Two lines `m` and
`m'`, whose ends are in the given position, would meet above `s` and below `s`. -/
theorem false_of_two_meetings (h : IsSignSystem 𝒱) {t m m' : E} {N e e' : E → SignType}
    (hQ : Q ∈ 𝒱) (hQg : Q g = 0) (hQs : Q s = 0) (hQt : Q t ≠ 0) (hN : N ∈ 𝒱) (hNg : N g = 0)
    (hNt : N t = 0) (hNs : N s = 1) (he : e ∈ 𝒱) (heg : e g = 1) (hes : e s = 1) (hem : e m = 0)
    (he' : e' ∈ 𝒱) (heg' : e' g = 1) (hes' : e' s = -1) (hem' : e' m' = 0) (p1 : Q m ≠ 0)
    (p1' : Q m' ≠ 0) (h1 : e m' = 0 ∨ e m' = Q m') (h1' : e' m = 0 ∨ e' m = Q m)
    (a1 : N m = 0 ∨ N m = Q m) (a2 : N m' = 0 ∨ N m' = -Q m') (a3 : ¬(N m = 0 ∧ N m' = 0))
    (hmm : m ≠ m') : False := by
  -- the ends of `m` and `m'` on the other side of `s`
  obtain ⟨Z, hZ, b1, b2, b3, b4⟩ : ∃ Z ∈ 𝒱, Z m = 0 ∧ Z g = 0 ∧ Z s = -1 ∧ Z m' = Q m' := by
    rcases a1 with a1 | a1
    · exact ⟨-N, h.neg_mem hN, by simp [a1], by simp [hNg], by simp [hNs], by
        rw [Pi.neg_apply, a2.resolve_left fun h2 => a3 ⟨a1, h2⟩, neg_neg]⟩
    · obtain ⟨Z, hZ, b1, b2, -, b3⟩ := h.exists_between (g := t) (f := m) (s := Q t) hQ
        (h.neg_mem hN) hQg (by simp [hNg]) p1 (by rw [Pi.neg_apply, a1]) hQt rfl
        (Or.inl (by simp [hNt]))
      have b4 := b3 s
      have b5 := b3 m'
      rw [Pi.neg_apply] at b4 b5
      rw [hQs, hNs] at b4
      refine ⟨Z, hZ, b2, b1, ?_, ?_⟩
      · clear * - b4
        signs
      · clear * - b5 a2 p1'
        signs
  obtain ⟨Z', hZ', b1', b2', b3', b4'⟩ : ∃ Z ∈ 𝒱, Z m' = 0 ∧ Z g = 0 ∧ Z s = 1 ∧ Z m = Q m := by
    rcases a2 with a2 | a2
    · exact ⟨N, hN, a2, hNg, hNs, a1.resolve_left fun h2 => a3 ⟨h2, a2⟩⟩
    · obtain ⟨Z, hZ, b1, b2, -, b3⟩ := h.exists_between (g := t) (f := m') (s := Q t) hQ
        hN hQg hNg p1' a2 hQt rfl (Or.inl hNt)
      have b4 := b3 s
      have b5 := b3 m
      rw [hQs, hNs] at b4
      refine ⟨Z, hZ, b2, b1, ?_, ?_⟩
      · clear * - b4
        signs
      · clear * - b5 a1 p1
        signs
  obtain ⟨V, hV, c1, c2, c3, c4⟩ := h.exists_meet_same_side (g := g) (s := s) he hZ hmm hem heg
    hes (by decide) (b4 ▸ h1) b1 b2 b3 (b4 ▸ p1')
  obtain ⟨V', hV', c1', c2', c3', c4'⟩ := h.exists_meet_same_side (g := g) (s := s) he' hZ'
    hmm.symm hem' heg' hes' (by decide) (b4' ▸ h1') b1' b2' (by rw [b3']; rfl) (b4' ▸ p1)
  rw [h.eq_of_affine hV hV' hmm c3 c3' c1 c2 c2' c1', c4] at c4'
  exact absurd c4' (by decide)

/-- **An attached vertex.** If the last vertex `e` on `k'` before `U` and the last vertex `e'` on
`l'` before `D` are both on the line `t`, and `e` is not on `l`, then the common vertex of `t` and
`l` is attached to `s`. -/
theorem exists_isAttached (h : IsSignSystem 𝒱) {t : E} (ht : Out g s k l k' l' t)
    {e e' : E → SignType} (he : e ∈ 𝒱) (he' : e' ∈ 𝒱) (hek : e k' = 0) (heg : e g = 1)
    (hec : Conf e U) (hel' : e' l' = 0) (heg' : e' g = 1) (hec' : Conf e' D) (hes : e s = 1)
    (hel : e l' = U l') (hes' : e' s = -1) (hek' : e' k' = D k') (hl' : e' l = -U l)
    (hl : e l ≠ 0) (het : e t = 0) (het' : e' t = 0) : ∃ F, IsAttached 𝒱 s F := by
  obtain ⟨-, ⟨hyk, hys, hyl⟩, ⟨-, hy's, -⟩, ⟨hUk, hUg, hUk'⟩, hDl, hDg, hDl'⟩ := q.zeros
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨a5, a6⟩, a7, a8⟩ := q.signs_sides
  obtain ⟨t1, -, -, t4, t5⟩ := q.signs_out ht
  have h3 : e l = U l := ((hec l).resolve_left hl).resolve_left a1
  obtain ⟨F, hF, f1, f2, f3, f4⟩ := h.exists_between (g := g) (f := l) he he' het het' hl
    (by rw [h3, hl']) one_ne_zero heg (Or.inr heg')
  obtain ⟨W, hW, w1, w2, w3, w4⟩ := h.exists_between (g := g) (f := s) he he' het het'
    (by rw [hes]; decide) (by rw [hes, hes']) one_ne_zero heg (Or.inr heg')
  have hFy : F ≠ y := fun h5 => t1 (by rw [← t4, ← h5, f1])
  have g1 : ∀ i, y i = 0 → F i = -D i := fun i hi =>
    h.sign_of_last q.y_mem q.D_mem hF hyl hDl f2 q.y_g hDg f3 q.yD hFy hi
  have g2 : F s = 1 := by rw [g1 s hys, q.D_s, neg_neg]
  have g3 : F k = -D k := g1 k hyk
  have b1 : ∀ {x v : SignType}, SignBetween 0 x v → v = x := fun h5 => by signs
  have b2 : ∀ {x v : SignType}, SignBetween x 0 v → v = x := fun h5 => by signs
  have g4 : F k' = D k' ∧ W k' = D k' := by
    have h5 := f4 k'
    have h6 := w4 k'
    rw [hek, hek'] at h5 h6
    exact ⟨b1 h5, b1 h6⟩
  have g5 : F l' = U l' ∧ W l' = U l' := by
    have h5 := f4 l'
    have h6 := w4 l'
    rw [hel, hel'] at h5 h6
    exact ⟨b2 h5, b2 h6⟩
  have g6 : W k = -D k := by
    have h5 := h.between (g := g) (f := t) q.y'_mem q.y_mem hW hy's hys
      (by rw [t5]; exact fun h6 => t1 (sign_eq_zero_of_neg h6))
      (by rw [t5, t4, neg_neg]) one_ne_zero q.y'_g (Or.inr q.y_g) w2 w1 w3 k
    rw [hyk, a7] at h5
    exact b2 h5
  have g7 : ∀ i, Out g s k l k' l' i → i ≠ t → F i = Q i ∧ W i = Q i := fun i hi hit => by
    obtain ⟨i1, i2, i3, -⟩ := q.signs_out hi
    have h5 : ¬(e i = 0 ∧ e' i = 0) := fun h5 => by
      have h6 := h.eq_of_affine he he' hit heg heg' h5.1 het h5.2 het'
      rw [h6, hes] at hes'
      exact absurd hes' (by decide)
    have h7 := hec i
    have h8 := hec' i
    rw [i2] at h7
    rw [i3] at h8
    have key : ∀ {v : SignType}, SignBetween (e i) (e' i) v → v = Q i := fun h9 => by
      clear * - h9 h7 h8 h5 i1
      signs
    exact ⟨key (f4 i), key (w4 i)⟩
  have hcases : ∀ i, i = g ∨ i = s ∨ i = k ∨ i = l ∨ i = k' ∨ i = l' ∨ i = t ∨
      (Out g s k l k' l' i ∧ i ≠ t) := fun i => by unfold Out; tauto
  have hzero : ∀ i, F i = 0 → i = l ∨ i = t := fun i h5 => by
    rcases hcases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨h6, h7⟩
    · exact (one_ne_zero (f3.symm.trans h5)).elim
    · exact (one_ne_zero (g2.symm.trans h5)).elim
    · exact (a3 (sign_eq_zero_of_neg (g3.symm.trans h5))).elim
    · exact Or.inl rfl
    · exact (a4 (g4.1.symm.trans h5)).elim
    · exact (a2 (g5.1.symm.trans h5)).elim
    · exact Or.inr rfl
    · exact ((q.signs_out h6).1 ((g7 i h6 h7).1.symm.trans h5)).elim
  refine ⟨F, ⟨hF, l, t, ht.2.2.2.1.symm, fun i => ⟨hzero i, ?_⟩⟩, by rw [g2]; decide,
    fun i h5 => ?_⟩
  · rintro (rfl | rfl) <;> assumption
  rcases hzero i h5 with rfl | rfl
  · refine ⟨y, q.y_mem, hyl, hys, fun j => ?_⟩
    rcases hcases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨h6, h7⟩
    · exact Or.inr (Or.inr (f3.trans q.y_g.symm))
    · exact Or.inr (Or.inl hys)
    · exact Or.inr (Or.inl hyk)
    · exact Or.inl f2
    · exact Or.inr (Or.inr (g4.1.trans a5.symm))
    · exact Or.inr (Or.inr (g5.1.trans a6.symm))
    · exact Or.inl f1
    · exact Or.inr (Or.inr ((g7 j h6 h7).1.trans (q.signs_out h6).2.2.2.1.symm))
  · refine ⟨W, hW, w1, w2, fun j => ?_⟩
    rcases hcases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨h6, h7⟩
    · exact Or.inr (Or.inr (f3.trans w3.symm))
    · exact Or.inr (Or.inl w2)
    · exact Or.inr (Or.inr (g3.trans g6.symm))
    · exact Or.inl f2
    · exact Or.inr (Or.inr (g4.1.trans g4.2.symm))
    · exact Or.inr (Or.inr (g5.1.trans g5.2.symm))
    · exact Or.inl f1
    · exact Or.inr (Or.inr ((g7 j h6 h7).1.trans (g7 j h6 h7).2.symm))

/-- **The common vertices of opposite sides.** Let `A` be the common vertex of `k'` and `l`, and `B`
that of `k` and `l'`. If `g` is bad and no vertex is attached to `s`, then no other line separates
`Q` and `A`, or no other line separates `Q` and `B`. -/
theorem key [Finite E] (h : IsSignSystem 𝒱) {t : E} (hb : IsBad 𝒱 g s t)
    (hs : ∀ X, ¬IsAttached 𝒱 s X) {A B : E → SignType} (hA : A ∈ 𝒱) (hAk : A k' = 0)
    (hAl : A l = 0) (hAg : A g = 1) (hB : B ∈ 𝒱) (hBk : B k = 0) (hBl : B l' = 0)
    (hBg : B g = 1) : (∀ m, Out g s k l k' l' m → A m = 0 ∨ A m = Q m) ∨
      ∀ m, Out g s k l k' l' m → B m = 0 ∨ B m = Q m := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ := q.lines_ne
  obtain ⟨⟨hQg, hQs⟩, -, -, ⟨hUk, hUg, hUk'⟩, hDl, hDg, hDl'⟩ := q.zeros
  have ht := q.out_of_isSingle hb.right hb.ne
  obtain ⟨t1, t2, t3, -⟩ := q.signs_out ht
  -- the end `N` of `t` on the side of `U`
  obtain ⟨N, hN, hNg, hNt, hNs⟩ : ∃ N ∈ 𝒱, N g = 0 ∧ N t = 0 ∧ N s = 1 := by
    refine h.exists_meet_sign (g := s) hb.right.1.symm (by decide) fun X hX h1 h2 h3 => ?_
    rcases h.eq_or_eq_neg hX q.Q_mem n1 h1 h3 hQg hQs with rfl | rfl
    · exact t1 h2
    · exact t1 (by simp [h2])
  obtain ⟨e, he, e', he', ⟨hek, heg, hec⟩, ⟨hel', heg', hec'⟩, ⟨hes, hel, hek0⟩, hes', hek', hl'⟩ :=
    q.exists_last_sides h ht
  have hside := q.signs_sides.1
  have hU : ∀ {m}, Out g s k l k' l' m → e m = 0 ∨ e m = Q m := fun {m} hm => by
    obtain ⟨m1, m2, -⟩ := q.signs_out hm
    exact m2 ▸ (hec m).imp_right fun h1 => h1.resolve_left (m2 ▸ m1)
  have hD : ∀ {m}, Out g s k l k' l' m → e' m = 0 ∨ e' m = Q m := fun {m} hm => by
    obtain ⟨m1, -, m2, -⟩ := q.signs_out hm
    exact m2 ▸ (hec' m).imp_right fun h1 => h1.resolve_left (m2 ▸ m1)
  by_cases h1 : e l = 0
  · -- `A` is the last vertex on `k'`
    refine Or.inl fun m hm => ?_
    rw [← h.eq_of_affine hA he n13 hAg heg hAl hAk h1 hek]
    exact hU hm
  by_cases h2 : e' k = 0
  · refine Or.inr fun m hm => ?_
    rw [← h.eq_of_affine hB he' n12 hBg heg' hBk hBl h2 hel']
    exact hD hm
  exfalso
  have hel0 : e' l ≠ 0 := fun hl =>
    h.not_two_of_infinity he' q.D_mem heg' hDg n14.symm hel' hl hDl' hDl
  -- the lines `m` through `e` and `m'` through `e'`
  obtain ⟨m, hmk, hem, hm⟩ := h.exists_line_before hb hN hNg hNt (hNs ▸ one_ne_zero) q.U_mem hUg
    (t2 ▸ t1) hUk' n4.symm (q.U_s.trans hNs.symm) he hek heg hec
  obtain ⟨m', hmk', hem', hm'⟩ := h.exists_line_before hb (h.neg_mem hN) (by simp [hNg])
    (by simp [hNt]) (by rw [Pi.neg_apply, hNs]; decide) q.D_mem hDg (t3 ▸ t1) hDl' n5.symm
    (by rw [Pi.neg_apply, hNs, q.D_s]) he' hel' heg' hec'
  have hmout : Out g s k l k' l' m := by
    refine ⟨?_, ?_, ?_, ?_, hmk, ?_⟩ <;> rintro rfl
    · exact one_ne_zero (heg.symm.trans hem)
    · exact one_ne_zero (hes.symm.trans hem)
    · exact hek0 hem
    · exact h1 hem
    · exact hside.2.1 (hel.symm.trans hem)
  have hmout' : Out g s k l k' l' m' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hmk'⟩ <;> rintro rfl
    · exact one_ne_zero (heg'.symm.trans hem')
    · exact absurd (hes'.symm.trans hem') (by decide)
    · exact h2 hem'
    · exact hel0 hem'
    · exact hside.2.2.2 (hek'.symm.trans hem')
  obtain ⟨p1, p2, -⟩ := q.signs_out hmout
  obtain ⟨p1', -, p3', -⟩ := q.signs_out hmout'
  rw [Pi.neg_apply] at hm'
  have a1 : N m = 0 ∨ N m = Q m := hm.imp (fun (h1 : m = t) => h1 ▸ hNt)
    fun h1 => by rw [← h1.2, p2]
  have a2 : N m' = 0 ∨ N m' = -Q m' := hm'.imp (fun (h1 : m' = t) => h1 ▸ hNt)
    fun h1 => by rw [← p3', h1.2, neg_neg]
  have hNout : ∀ i, Out g s k l k' l' i → N i = 0 → i = t := fun i hi hi' =>
    (hb.right.2 N hN hNg hNt i hi').resolve_left hi.1
  by_cases hmt : m = t ∧ m' = t
  · obtain ⟨F, hF⟩ := q.exists_isAttached h ht he he' hek heg hec hel' heg' hec' hes hel hes'
      hek' hl' h1 (hmt.1 ▸ hem) (hmt.2 ▸ hem')
    exact hs F hF
  · -- `m` and `m'` meet on both sides of `s`
    have a3 : ¬(N m = 0 ∧ N m' = 0) := fun h3 => hmt ⟨hNout m hmout h3.1, hNout m' hmout' h3.2⟩
    refine false_of_two_meetings h q.Q_mem hQg hQs t1 hN hNg hNt hNs he heg hes hem he' heg' hes'
      hem' p1 p1' (hU hmout') (hD hmout) a1 a2 a3 ?_
    rintro rfl
    clear * - a1 a2 a3 p1
    signs

end Square

namespace IsSignSystem

variable {g s t t' : E}

/-- The ends of the three lines through a triple vertex are neighbours. -/
theorem conf_of_triple (h : IsSignSystem 𝒱) {y P R T : E → SignType} {i j : E} {σ : SignType}
    (hσ : σ ≠ 0) (hy : ∀ e, y e = 0 ↔ e = i ∨ e = s ∨ e = j)
    (hP : P ∈ 𝒱 ∧ P g = 0 ∧ P i = 0 ∧ P t = σ ∧ Conf y P ∧ P s = 1)
    (hR : R ∈ 𝒱 ∧ R g = 0 ∧ R j = 0 ∧ R t = σ ∧ Conf y R ∧ R s = -1)
    (hT : T ∈ 𝒱 ∧ T g = 0 ∧ T s = 0 ∧ T t = σ ∧ Conf y T) : Conf T P ∧ Conf T R := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hP
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hR
  obtain ⟨u1, u2, u3, u4, u5⟩ := hT
  have h1 := h.between (g := t) (f := s) p1 r1 u1 p2 r2 (by rw [p6]; decide) (by rw [p6, r6]) hσ p4
    (Or.inr r4) u2 u3 u4
  refine ⟨fun e => ?_, fun e => ?_⟩
  all_goals
    have h2 := h1 e
    have h3 := p5 e
    have h4 := r5 e
    have h5 := u5 e
    by_cases h6 : y e = 0
    · rcases (hy e).1 h6 with rfl | rfl | rfl
      · clear * - h2 p3
        signs
      · exact Or.inl u3
      · clear * - h2 r3
        signs
    · clear * - h3 h4 h5 h6
      signs

/-- Let `s` be a bad line, and let `g` be one of its ordinary lines. The vertex `Q` on `g` and `s`
has a neighbour on `g` that is on exactly three lines. -/
theorem exists_next_triple [Finite E] (h : IsSignSystem 𝒱) (hb : IsBad 𝒱 s g t)
    {Q : E → SignType} (hQ : Q ∈ 𝒱) (hQg : Q g = 0) (hQs : Q s = 0) :
    ∃ U i j, U ∈ 𝒱 ∧ U s = 1 ∧ (∀ e, U e = 0 ↔ e = i ∨ e = g ∨ e = j) ∧ Conf Q U := by
  have hQt : Q t ≠ 0 := fun h1 => (hb.left.2 Q hQ hQs hQg t h1).elim hb.right.1 hb.ne.symm
  obtain ⟨U, i, j, -, -, T, h1, h2, -, -, h3, -, -, h4, h5, h6, h7, h8⟩ :=
    h.exists_triple hb.symm hQt
  have hT : T = Q := h.eq_of_sign hQ h4 hb.left.1 hQg hQs h6 h5 hQt h7
  exact ⟨U, i, j, h1, h2, h3, hT ▸ h8.symm⟩

/-- A triple vertex `y` on the line `s` whose three ends are the neighbour `U` of `Q` on `g`, the
vertex `Q` and the neighbour `D` of `Q`. -/
theorem exists_side [Finite E] (h : IsSignSystem 𝒱) (hb : IsBad 𝒱 g s t) {Q U D : E → SignType}
    (hQ : Q ∈ 𝒱) (hQg : Q g = 0) (hQs : Q s = 0) (hU : U ∈ 𝒱) (hUg : U g = 0) (hUs : U s = 1)
    (hQU : Conf Q U) (hD : D ∈ 𝒱) (hDg : D g = 0) (hDs : D s = -1) (hQD : Conf Q D) :
    ∃ y k l, y ∈ 𝒱 ∧ y g = 1 ∧ y t = Q t ∧ k ≠ l ∧ (∀ e, y e = 0 ↔ e = k ∨ e = s ∨ e = l) ∧
      Conf y U ∧ Conf y Q ∧ Conf y D ∧ U k = 0 ∧ D l = 0 := by
  have hgs : g ≠ s := hb.left.1.symm
  have hQt : Q t ≠ 0 := fun h1 => (hb.left.2 Q hQ hQg hQs t h1).elim hb.right.1 hb.ne.symm
  obtain ⟨y, k, l, P, R, T, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h.exists_triple hb.symm hQt
  have hT : T = Q := h.eq_of_sign hQ a8.1 hgs hQg hQs a8.2.1 a8.2.2.1 hQt a8.2.2.2.1
  subst hT
  obtain ⟨Q1, Q2⟩ := h.conf_of_triple hQt a5 a6 a7 a8
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := a6
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := a7
  have hUP : U = P := h.next_unique hQ p1 hU hgs hQg p2 hUg hQs (by rw [p6]; decide)
    (hUs.trans p6.symm) Q1 hQU
  have hDR : D = R := h.next_unique hQ r1 hD hgs hQg r2 hDg hQs (by rw [r6]; decide)
    (hDs.trans r6.symm) Q2 hQD
  subst hUP hDR
  exact ⟨y, k, l, a1, a2, a3, a4, a5, p5, a8.2.2.2.2, r5, p3, r3⟩

/-- **Two bad lines with a common ordinary vertex** are the diagonals of a quadrilateral. -/
theorem exists_square [Finite E] (h : IsSignSystem 𝒱) (hb : IsBad 𝒱 g s t)
    (hb' : IsBad 𝒱 s g t') : ∃ k l k' l' Q U D y y', Square 𝒱 g s k l k' l' Q U D y y' := by
  have hgs : g ≠ s := hb.left.1.symm
  obtain ⟨Q, hQ, hQg, hQs⟩ := h.exists_meet hgs
  have hQt : Q t ≠ 0 := fun h1 => (hb.left.2 Q hQ hQg hQs t h1).elim hb.right.1 hb.ne.symm
  have hn : ∀ {x : SignType}, -x = 0 ↔ x = 0 := fun {x} => by revert x; decide
  obtain ⟨U, i, j, c1, c2, c3, c4⟩ := h.exists_next_triple hb' hQ hQg hQs
  obtain ⟨D', i', j', d1, d2, d3, d4⟩ := h.exists_next_triple hb' (h.neg_mem hQ) (by simp [hQg])
    (by simp [hQs])
  obtain ⟨D, rfl⟩ : ∃ D, D' = -D := ⟨-D', by simp⟩
  have hD : D ∈ 𝒱 := by simpa using h.neg_mem d1
  have hUg : U g = 0 := (c3 g).2 (by simp)
  have hDg : D g = 0 := hn.1 ((d3 g).2 (by simp))
  have hDs : D s = -1 := by rw [← d2, Pi.neg_apply, neg_neg]
  have hQD : Conf Q D := by simpa using d4.neg
  obtain ⟨y, k, l, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ :=
    h.exists_side hb hQ hQg hQs c1 hUg c2 c4 hD hDg hDs hQD
  obtain ⟨y', l', k', b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ :=
    h.exists_side hb (h.neg_mem hQ) (by simp [hQg]) (by simp [hQs]) d1 (by simp [hDg]) d2 d4
      (h.neg_mem c1) (by simp [hUg]) (by simp [c2]) c4.neg
  -- the sides are different
  have hyy : ∀ i, i ≠ s → y i = 0 → y' i = 0 → False := fun i hi h1 h2 => by
    rw [h.eq_of_affine a1 b1 hi a2 b2 h1 ((a5 s).2 (by simp)) h2 ((b5 s).2 (by simp)), a3,
      Pi.neg_apply] at b3
    exact hQt (sign_eq_zero_of_eq_neg b3)
  have hsk : k ≠ s := fun h1 => absurd (c2.symm.trans (h1 ▸ a9)) (by decide)
  have hsl : l ≠ s := fun h1 => absurd (hDs.symm.trans (h1 ▸ a10)) (by decide)
  have hyk := (a5 k).2 (by simp)
  have hyl := (a5 l).2 (by simp)
  have hyk' := (b5 k').2 (by simp)
  have hyl' := (b5 l').2 (by simp)
  have hkk' : k ≠ k' := fun h1 => hyy k hsk hyk (h1 ▸ hyk')
  have hll' : l ≠ l' := fun h1 => hyy l hsl hyl (h1 ▸ hyl')
  have hne : ∀ {y : E → SignType} {i : E}, y g = 1 → y i = 0 → i ≠ g := fun h1 h2 h3 =>
    one_ne_zero (h1.symm.trans (h3 ▸ h2))
  have hU1 := (c3 k).1 a9
  have hU2 := (c3 k').1 (hn.1 b10)
  have hD1 := (d3 l).1 (hn.2 a10)
  have hD2 := (d3 l').1 b9
  have hthree : ∀ {i j k k' e : E}, k = i ∨ k = g ∨ k = j → k' = i ∨ k' = g ∨ k' = j → k ≠ k' →
      k ≠ g → k' ≠ g → (e = i ∨ e = g ∨ e = j ↔ e = k ∨ e = g ∨ e = k') := by
    intro i j k k' e h1 h2 h3 h4 h5
    clear * - h1 h2 h3 h4 h5
    grind
  exact ⟨k, l, k', l', Q, U, D, y, y', hQ, a1, b1, c1, hD,
    ⟨a4, hkk', fun h1 => hyy k hsk hyk (h1 ▸ hyl'), fun h1 => hyy l hsl hyl (h1 ▸ hyk'), hll',
      b4.symm⟩, fun e => ⟨hb.left.2 Q hQ hQg hQs e, by rintro (rfl | rfl) <;> assumption⟩, a5,
    fun e => (b5 e).trans ⟨fun h => h.elim (fun h => .inr (.inr h)) fun h => h.elim
      (fun h => .inr (.inl h)) .inl, fun h => h.elim (fun h => .inr (.inr h)) fun h => h.elim
      (fun h => .inr (.inl h)) .inl⟩,
    fun e => (c3 e).trans (hthree hU1 hU2 hkk' (hne a2 hyk) (hne b2 hyk')),
    fun e => (hn.symm.trans (d3 e)).trans (hthree hD1 hD2 hll' (hne a2 hyl) (hne b2 hyl')),
    a2, b2, c2, hDs, c4, hQD, a7.symm, b7.symm, a6, a8, b8, b6⟩

/-- Let `g` be a bad line with the ordinary lines `s` and `t`. If all lines except for `t` and the
six lines of a `Square` pass through a vertex in the affine part, then there are no such lines. -/
theorem eq_of_forall_out (h : IsSignSystem 𝒱) (hb : IsBad 𝒱 g s t) {k l k' l' : E}
    {Q U D y y' X : E → SignType} (q : Square 𝒱 g s k l k' l' Q U D y y') (hX : X ∈ 𝒱)
    (hXg : X g = 1) (h1 : ∀ m, Square.Out g s k l k' l' m → X m = 0) {m : E}
    (hm : Square.Out g s k l k' l' m) : m = t := by
  by_contra hmt
  have hms : ¬IsSingle 𝒱 g m := fun h2 => (hb.eq_or_eq m h2).elim hm.2.1 hmt
  rw [IsSingle, not_and] at hms
  have h2 := hms hm.1
  push Not at h2
  obtain ⟨M, hM, h3, h4, i, h5, h6, h7⟩ := h2
  obtain ⟨m1, m2, m3, -⟩ := q.signs_out hm
  obtain ⟨⟨hQg, hQs⟩, -, -, ⟨hUk, hUg, hUk'⟩, hDl, hDg, hDl'⟩ := q.zeros
  -- `M` is not one of the vertices `Q`, `U`, `D`
  have key : ∀ V ∈ 𝒱, V g = 0 → V i = 0 → V m ≠ 0 → False := fun V hV h8 h9 h10 => by
    rcases h.eq_or_eq_neg hV hM h6 h9 h8 h5 h3 with rfl | rfl
    · exact h10 h4
    · exact h10 (sign_eq_zero_of_neg h4)
  refine h.not_two_of_infinity hX hM hXg h3 h7 (h1 i ⟨h6, ?_, ?_, ?_, ?_, ?_⟩) (h1 m hm) h5 h4 <;>
    rintro rfl
  · exact key Q q.Q_mem hQg hQs m1
  · exact key U q.U_mem hUg hUk (m2 ▸ m1)
  · exact key D q.D_mem hDg hDl (m3 ▸ m1)
  · exact key U q.U_mem hUg hUk' (m2 ▸ m1)
  · exact key D q.D_mem hDg hDl' (m3 ▸ m1)

/-- A finite set that consists of seven elements. -/
private theorem card_eq_seven {a₁ a₂ a₃ a₄ a₅ a₆ a₇ : E}
    (h₁ : a₁ ∉ ([a₂, a₃, a₄, a₅, a₆, a₇] : List E)) (h₂ : a₂ ∉ ([a₃, a₄, a₅, a₆, a₇] : List E))
    (h₃ : a₃ ∉ ([a₄, a₅, a₆, a₇] : List E)) (h₄ : a₄ ∉ ([a₅, a₆, a₇] : List E))
    (h₅ : a₅ ∉ ([a₆, a₇] : List E)) (h₆ : a₆ ≠ a₇)
    (h : ∀ m, m ∈ ([a₁, a₂, a₃, a₄, a₅, a₆, a₇] : List E)) : Nat.card E = 7 := by
  classical
  have hn : ([a₁, a₂, a₃, a₄, a₅, a₆, a₇] : List E).Nodup := by
    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true]
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
  let F : Fintype E := ⟨⟨([a₁, a₂, a₃, a₄, a₅, a₆, a₇] : List E), hn⟩, h⟩
  rw [Nat.card_eq_fintype_card]
  rfl

/-- The combination of the four alternatives of `Square.key`. -/
private theorem forall_zero_or {p : E → Prop} {Q A B : E → SignType} (hQ : ∀ m, p m → Q m ≠ 0)
    (r1 : (∀ m, p m → A m = 0 ∨ A m = Q m) ∨ ∀ m, p m → B m = 0 ∨ B m = Q m)
    (r2 : (∀ m, p m → A m = 0 ∨ A m = (-Q) m) ∨ ∀ m, p m → B m = 0 ∨ B m = (-Q) m)
    (r3 : (∀ m, p m → A m = 0 ∨ A m = Q m) ∨ ∀ m, p m → (-B) m = 0 ∨ (-B) m = Q m)
    (r4 : (∀ m, p m → A m = 0 ∨ A m = (-Q) m) ∨ ∀ m, p m → (-B) m = 0 ∨ (-B) m = (-Q) m) :
    (∀ m, p m → A m = 0) ∨ ∀ m, p m → B m = 0 := by
  have h1 : ∀ {x z : SignType}, z ≠ 0 → (x = 0 ∨ x = z) → (x = 0 ∨ x = -z) → x = 0 := by decide
  have h2 : ∀ {x z : SignType}, (-x = 0 ∨ -x = z) → (x = 0 ∨ x = -z) := by decide
  have h3 : ∀ {x z : SignType}, (-x = 0 ∨ -x = -z) → (x = 0 ∨ x = z) := by decide
  rcases r1 with r1 | r1 <;> rcases r2 with r2 | r2
  · exact Or.inl fun m hm => h1 (hQ m hm) (r1 m hm) (r2 m hm)
  · exact r4.imp (fun r4 m hm => h1 (hQ m hm) (r1 m hm) (r4 m hm))
      fun r4 m hm => h1 (hQ m hm) (h3 (r4 m hm)) (r2 m hm)
  · exact r3.imp (fun r3 m hm => h1 (hQ m hm) (r3 m hm) (r2 m hm))
      fun r3 m hm => h1 (hQ m hm) (r1 m hm) (h2 (r3 m hm))
  · exact Or.inr fun m hm => h1 (hQ m hm) (r1 m hm) (r2 m hm)

/-- **Two bad lines whose common vertex is ordinary** exist only if there are seven lines. -/
theorem card_eq_seven_of_isBad [Finite E] (h : IsSignSystem 𝒱) (hb : IsBad 𝒱 g s t)
    (hb' : IsBad 𝒱 s g t') : Nat.card E = 7 := by
  obtain ⟨k, l, k', l', Q, U, D, y, y', q⟩ := h.exists_square hb hb'
  have ht := q.out_of_isSingle hb.right hb.ne
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ := q.lines_ne
  obtain ⟨-, ⟨hyk, hys, hyl⟩, -, ⟨hUk, hUg, hUk'⟩, hDl, hDg, hDl'⟩ := q.zeros
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨a5, a6⟩, -⟩ := q.signs_sides
  -- the common vertices `A` of `k'` and `l`, and `B` of `k` and `l'`
  obtain ⟨A, hA, hAk, hAl, hAg⟩ := h.exists_meet_sign (g := g) n13.symm one_ne_zero
    fun X hX h1 h2 h3 => by
      rcases h.eq_or_eq_neg hX q.U_mem n4 h3 h1 hUg hUk' with rfl | rfl
      · exact a1 h2
      · exact a1 (by simp [h2])
  obtain ⟨B, hB, hBk, hBl, hBg⟩ := h.exists_meet_sign (g := g) n12 one_ne_zero
    fun X hX h1 h2 h3 => by
      rcases h.eq_or_eq_neg hX q.U_mem n2 h3 h1 hUg hUk with rfl | rfl
      · exact a2 h2
      · exact a2 (by simp [h2])
  have hAs : A s = 1 := by
    rw [h.sign_of_last (g := g) q.y_mem q.D_mem hA hyl hDl hAl q.y_g hDg hAg q.yD
      (fun h1 => a4 (by rw [← a5, ← h1, hAk])) hys, q.D_s, neg_neg]
  have hBs : B s = -1 := by
    rw [h.sign_of_last (g := g) q.y_mem q.U_mem hB hyk hUk hBk q.y_g hUg hBg q.yU
      (fun h1 => a2 (by rw [← a6, ← h1, hBl])) hys, q.U_s]
  have hB' := h.neg_mem hB
  have r1 := q.key h hb hb'.not_attached hA hAk hAl hAg hB hBk hBl hBg
  have r2 := (q.reflect h).key h hb hb'.not_attached hA hAl hAk hAg hB hBl hBk hBg
  have r3 := (q.swap h).key h hb' hb.not_attached hA hAl hAk hAs hB' (by simp [hBk])
    (by simp [hBl]) (by simp [hBs])
  have r4 := ((q.swap h).reflect h).key h hb' hb.not_attached hA hAk hAl hAs hB' (by simp [hBl])
    (by simp [hBk]) (by simp [hBs])
  have o2 : ∀ {m}, Square.Out g s k l k' l' m → Square.Out g s l' k' l k m :=
    fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h6, h5, h4, h3⟩
  have o3 : ∀ {m}, Square.Out g s k l k' l' m → Square.Out s g k k' l l' m :=
    fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h2, h1, h3, h5, h4, h6⟩
  have o4 : ∀ {m}, Square.Out g s k l k' l' m → Square.Out s g l' l k' k m :=
    fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h2, h1, h6, h4, h5, h3⟩
  have hAB := forall_zero_or (fun m hm => (q.signs_out hm).1) r1
    (r2.imp (fun h1 m hm => h1 m (o2 hm)) fun h1 m hm => h1 m (o2 hm))
    (r3.imp (fun h1 m hm => h1 m (o3 hm)) fun h1 m hm => h1 m (o3 hm))
    (r4.imp (fun h1 m hm => h1 m (o4 hm)) fun h1 m hm => h1 m (o4 hm))
  have hall : ∀ m, Square.Out g s k l k' l' m → m = t := fun m hm => by
    rcases hAB with h1 | h1
    · exact h.eq_of_forall_out hb q hA hAg h1 hm
    · exact h.eq_of_forall_out hb q hB hBg h1 hm
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := ht
  refine card_eq_seven (a₁ := g) (a₂ := s) (a₃ := k) (a₄ := l) (a₅ := k') (a₆ := l') (a₇ := t)
    ?_ ?_ ?_ ?_ ?_ m6.symm fun m => ?_
  · simp [n1, n2, n3, n4, n5, m1.symm]
  · simp [n6, n7, n8, n9, m2.symm]
  · simp [n10, n11, n12, m3.symm]
  · simp [n13, n14, m4.symm]
  · simp [n15, m5.symm]
  · by_contra hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hm
    exact h7 (hall m ⟨h1, h2, h3, h4, h5, h6⟩)

end IsSignSystem

end TopComb.OrdinaryPoints
