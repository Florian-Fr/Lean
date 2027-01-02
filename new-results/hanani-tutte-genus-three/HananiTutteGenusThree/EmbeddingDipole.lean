import HananiTutteGenusThree.EmbeddingSurface
import HananiTutteGenusThree.EmbeddingRibbon

/-!
# A triangulation of the closed orientable surface of genus `g`

Milestone M5 (first part) of the proof of `EmbeddingRotationPrinciple`. The *dipole* with `n`
parallel edges between two vertices, with the same cyclic rotation `i ↦ i + 1` at both ends,
has darts `ZMod n × ZMod 2` (edge, end), rotation `+ (1, 0)`, reversal `+ (0, 1)`, and face
permutation `+ (1, 1)`. For even `n` the face permutation has two cycles, distinguished by
`i + s` modulo two (`faceCount_dipole`). For `n = 2g + 2` the Euler characteristic of the capped
ribbon surface is `2 - n + 2 = 2 - 2g`, so by the classification of surfaces
(`RibbonData.nonempty_homeomorph_orientable_surface`) the ribbon surface is a triangulation of the
closed orientable surface of genus `g`:

* `exists_triangulation_orientable`: for every `g` there is a finite connected, orientable
  triangulated closed surface `K` with `χ(K) = 2 - 2g` and `|K| ≃ₜ WordSpace (orientable g).word`.
-/

namespace HananiTutteGenusThree.Embedding

open Equiv Equiv.Perm HananiTutteGenusThree.RotationMinor HananiTutteGenusThree.Ribbon
open TopComb.TriangulatedSurfaces TopComb.Pseudomanifold

set_option linter.unusedSectionVars false

section Dipole

variable (n : ℕ) [NeZero n]

/-- The darts of the dipole: an edge and one of its two ends. -/
abbrev DDart : Type := ZMod n × ZMod 2

/-- The rotation `i ↦ i + 1` at both vertices. -/
def dNext : Perm (DDart n) := Equiv.addRight ((1 : ZMod n), (0 : ZMod 2))

/-- The reversal: the other end of the edge. -/
def dRev : Perm (DDart n) := Equiv.addRight ((0 : ZMod n), (1 : ZMod 2))

theorem addRight_pow_apply {G : Type} [AddGroup G] (c x : G) (k : ℕ) :
    ((Equiv.addRight c) ^ k) x = x + k • c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih, succ_nsmul, Equiv.coe_addRight]
    exact add_assoc _ _ _

theorem zmod2_cases : ∀ x y : ZMod 2, x = y ∨ x = y + 1 := by decide

theorem zmod2_add_one_ne : ∀ x : ZMod 2, x + 1 ≠ x := by decide

theorem zmod2_add_one_add_one : ∀ x : ZMod 2, x + 1 + 1 = x := by decide

theorem dipole_hyp (h2 : 2 ≤ n) :
    RotationHyp (dRev n) (dNext n) (fun d : DDart n => d.2) (fun d : DDart n => d.1) where
  rev_rev d := by
    show d + (0, 1) + (0, 1) = d
    ext
    · simp
    · simp only [Prod.snd_add]; exact zmod2_add_one_add_one d.2
  vertex_rev_ne d := by
    show (d + (0, 1)).2 ≠ d.2
    simp only [Prod.snd_add]
    exact zmod2_add_one_ne d.2
  edge_fibre d a := by
    show a.1 = d.1 ↔ a = d ∨ a = d + (0, 1)
    constructor
    · intro h
      rcases zmod2_cases a.2 d.2 with h' | h'
      · exact Or.inl (Prod.ext h h')
      · exact Or.inr (Prod.ext (by simp [h]) (by simp [h']))
    · rintro (rfl | rfl)
      · rfl
      · simp
  edge_surj i := ⟨(i, 0), rfl⟩
  degree v := by
    have e : {d : DDart n // d.2 = v} ≃ ZMod n :=
      ⟨fun d => d.1.1, fun i => ⟨(i, v), rfl⟩, fun d => by
        obtain ⟨⟨i, s⟩, hs⟩ := d
        simp only at hs
        subst hs
        rfl, fun _ => rfl⟩
    rw [Fintype.card_congr e, ZMod.card]
    exact h2
  rotation := by
    refine ⟨fun d => ?_, fun a b hab => ?_⟩
    · simp [dNext]
    · refine ⟨((b.1 - a.1).val : ℤ), ?_⟩
      rw [zpow_natCast, dNext, addRight_pow_apply]
      ext
      · simp
      · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero]
        exact hab

/-- The face permutation of the dipole is `+ (1, 1)`. -/
theorem dipole_facePerm (d : DDart n) : facePerm (dRev n) (dNext n) d = d + (1, 1) := by
  simp only [facePerm_apply, dNext, dRev, Equiv.coe_addRight, add_assoc, Prod.mk_add_mk, add_zero,
    zero_add]

/-- **For even `n` the dipole has two faces.** -/
theorem faceCount_dipole (h2 : 2 ∣ n) : faceCount (dRev n) (dNext n) = 2 := by
  let φ := facePerm (dRev n) (dNext n)
  let l : DDart n → ZMod 2 := fun d => ZMod.castHom h2 (ZMod 2) d.1 + d.2
  have hφ : ∀ d, φ d = d + (1, 1) := dipole_facePerm n
  have hpow : ∀ (k : ℕ) d, (φ ^ k) d = d + ((k : ZMod n), (k : ZMod 2)) := by
    intro k
    induction k with
    | zero => intro d; simp
    | succ k ih =>
      intro d
      rw [pow_succ', Perm.mul_apply, ih, hφ]
      ext <;> simp [add_assoc]
  have key : ∀ x y : ZMod 2, x + 1 + (y + 1) = x + y := by decide
  have hinv : ∀ d, l (φ d) = l d := by
    intro d
    simp only [l, hφ, Prod.fst_add, Prod.snd_add, map_add, map_one]
    exact key _ _
  unfold faceCount
  rw [cycleCard_eq_of_label φ l hinv (fun x => ⟨(0, x), by simp [l]⟩) ?_, Nat.card_zmod]
  intro a b hab
  refine ⟨((b.1 - a.1).val : ℤ), ?_⟩
  rw [zpow_natCast, hpow]
  ext
  · simp
  · simp only [Prod.snd_add, ZMod.natCast_val]
    have hc : ((b.1 - a.1).cast : ZMod 2) = ZMod.castHom h2 (ZMod 2) b.1 -
        ZMod.castHom h2 (ZMod 2) a.1 := by
      rw [← map_sub, ZMod.castHom_apply]
    rw [hc]
    simp only [l] at hab
    generalize ZMod.castHom h2 (ZMod 2) a.1 = x at hab ⊢
    generalize ZMod.castHom h2 (ZMod 2) b.1 = y at hab ⊢
    revert hab
    generalize a.2 = s
    generalize b.2 = t
    revert s t x y
    decide

end Dipole

/-- **A triangulation of the closed orientable surface of genus `g`**: a finite connected,
coherently orientable triangulated closed surface with Euler characteristic `2 - 2g`, whose
polyhedron is homeomorphic to `WordSpace (SurfaceType.orientable g).word`. -/
theorem exists_triangulation_orientable (g : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (K : PreAbstractSimplicialComplex X),
      IsTriangulatedSurface K ∧ IsConnectedComplex K ∧ IsOrientable K ∧
      K.eulerChar = 2 - 2 * (g : ℤ) ∧
      Nonempty (TopComb.Nerve.Poly K ≃ₜ WordSpace (SurfaceType.orientable g).word) := by
  have : NeZero (2 * g + 2) := ⟨by omega⟩
  have h := dipole_hyp (2 * g + 2) (by omega)
  let R := ribbonOfRotation h
  have hχ : R.surface.eulerChar = 2 - 2 * (g : ℤ) := by
    rw [eulerChar_ribbonOfRotation h, faceCount_dipole (2 * g + 2) ⟨g + 1, by ring⟩,
      ZMod.card, ZMod.card]
    push_cast
    ring
  have hc : ∀ x y : ZMod 2, Relation.ReflTransGen
      (fun a b => ∃ d, R.vertex d = a ∧ R.vertex (R.rev d) = b) x y := by
    intro x y
    rcases zmod2_cases y x with rfl | rfl
    · exact .refl
    · exact .single ⟨(0, x), rfl, rfl⟩
  exact ⟨_, inferInstance, inferInstance, R.surface, R.isTriangulatedSurface,
    R.connected_of_ribbon_connected hc, R.isOrientable, hχ,
    R.nonempty_homeomorph_orientable_surface hc g hχ⟩

end HananiTutteGenusThree.Embedding
