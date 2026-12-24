module

public import TopComb.Hom.HomologyTestExamples

/-!
# Graphs with a connected space of homomorphisms from a pentagon

Let `G` be a graph on the vertices `0, …, n - 1` such that `0`, `1`, `2` form a triangle.
`HomComplex.pathConnectedSpace_pentagon` is a criterion for `Hom(C₅, G)` to be path-connected, with
two conditions that can be decided for a given graph:

* a homomorphism `C₅ → G` whose values are not all in the triangle can be changed at one vertex to a
  homomorphism with a smaller value at this vertex;
* the two homomorphisms `pentagonTriangle ε 0`, `ε ∈ {true, false}`, from `C₅` to the triangle,
  which lie in different components of `Hom(C₅, K₃)`, are joined by a path in `Hom(C₅, G)`.

The first condition and the description of `Hom(C₅, K₃)` as two circles imply that every point of
`Hom(C₅, G)` is joined to one of these two homomorphisms. As an example, `Hom(C₅, K₄)` is
path-connected (`HomComplex.pathConnectedSpace_pentagon_complete_four`), and the homology test with
`C₅` gives the bound `4` for `K₄`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 19.3.4, Examples 2 and
  3, pp. 341–345.
-/

@[expose] public section

open SimpleGraph

namespace TopComb.HomComplex

/-! ### Homomorphisms from the pentagon -/

section Pentagon

variable {W : Type} {G : SimpleGraph W}

/-- The homomorphism from the pentagon given by a closed walk of length `5`. -/
def pentagonHom {a b c d e : W} (h₀ : G.Adj a b) (h₁ : G.Adj b c) (h₂ : G.Adj c d) (h₃ : G.Adj d e)
    (h₄ : G.Adj e a) : (cycleGraph 5).Adj →r G.Adj where
  toFun := ![a, b, c, d, e]
  map_rel' {u v} huv := by
    have key : ∀ u v : Fin 5, (cycleGraph 5).Adj u v → (u, v) ∈ ([(0, 1), (1, 0), (1, 2), (2, 1),
      (2, 3), (3, 2), (3, 4), (4, 3), (4, 0), (0, 4)] : List (Fin 5 × Fin 5)) := by decide
    have := key u v huv
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h₀, h₀.symm, h₁, h₁.symm, h₂, h₂.symm, h₃, h₃.symm, h₄, h₄.symm]

/-- Every homomorphism from the pentagon is given by a closed walk of length `5`. -/
theorem exists_pentagonHom (f : (cycleGraph 5).Adj →r G.Adj) :
    ∃ (a b c d e : W) (h₀ : G.Adj a b) (h₁ : G.Adj b c) (h₂ : G.Adj c d) (h₃ : G.Adj d e)
      (h₄ : G.Adj e a), f = pentagonHom h₀ h₁ h₂ h₃ h₄ :=
  ⟨f 0, f 1, f 2, f 3, f 4, f.map_rel (by decide), f.map_rel (by decide), f.map_rel (by decide),
    f.map_rel (by decide), f.map_rel (by decide), RelHom.ext fun v => by fin_cases v <;> rfl⟩

end Pentagon

/-- The homomorphism `pentagonTriangle ε 0` from `C₅` to `K₃`. For the two values of `ε` these
homomorphisms belong to the two different components of `Hom(C₅, K₃)`. -/
def pentagonTriangleHom (ε : Bool) : (cycleGraph 5).Adj →r (⊤ : SimpleGraph (Fin 3)).Adj :=
  ⟨pentagonTriangle ε 0, by revert ε; decide⟩

private theorem pentagonTrianglePath_zero (ε : Bool) :
    pentagonTrianglePath ε 0 = HomSp.ofRelHom (pentagonTriangleHom ε) := by
  refine HomSp.eq_ofRelHom fun v w hw => ?_
  rw [pt_pentagonTrianglePath, pentagonTrianglePt, intInterpolate, Int.fract_zero, Int.floor_zero]
    at hw
  by_contra hne
  refine hw ?_
  rw [zero_mul, add_zero, sub_zero, one_mul, Int.cast_zero]
  exact ite_eq_right fun h => hne h.symm

/-- Every point of `Hom(C₅, K₃)` is joined to one of the two homomorphisms
`pentagonTriangleHom ε`. -/
theorem exists_joined_pentagonTriangleHom
    (x : HomSp (cycleGraph 5).Adj (⊤ : SimpleGraph (Fin 3)).Adj) :
    ∃ ε, Joined x (HomSp.ofRelHom (pentagonTriangleHom ε)) := by
  obtain ⟨⟨ε, t⟩, rfl⟩ := pentagonTriangleMap_surjective x
  refine ⟨ε, ?_⟩
  rw [← pentagonTrianglePath_zero]
  exact (PathConnectedSpace.joined t ((0 : ℝ) : AddCircle (15 : ℝ))).map
    (pentagonTriangleMap.continuous.comp (Continuous.prodMk_right ε))

/-! ### The criterion -/

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- The triangle on the vertices `0`, `1`, `2`. -/
def firstTriangleHom (hn : 3 ≤ n) (hG : ∀ a b : Fin n, a.val < 3 → b.val < 3 → a ≠ b → G.Adj a b) :
    (⊤ : SimpleGraph (Fin 3)).Adj →r G.Adj :=
  ⟨Fin.castLE hn, fun {a b} h => hG _ _ a.isLt b.isLt fun he => h (Fin.castLE_injective hn he)⟩

/-- The closed walk `(a, b, c, d, e)` stays in the triangle on `0`, `1`, `2`, or one of its vertices
can be replaced with a smaller one. -/
def PentagonStep (G : SimpleGraph (Fin n)) (a b c d e : Fin n) : Prop :=
  (a.val < 3 ∧ b.val < 3 ∧ c.val < 3 ∧ d.val < 3 ∧ e.val < 3) ∨
    ∃ w, (w < a ∧ G.Adj e w ∧ G.Adj w b) ∨ (w < b ∧ G.Adj a w ∧ G.Adj w c) ∨
      (w < c ∧ G.Adj b w ∧ G.Adj w d) ∨ (w < d ∧ G.Adj c w ∧ G.Adj w e) ∨
      (w < e ∧ G.Adj d w ∧ G.Adj w a)

instance (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a b c d e : Fin n) :
    Decidable (PentagonStep G a b c d e) := by
  unfold PentagonStep
  infer_instance

/-- **A criterion for `Hom(C₅, G)` to be path-connected.** Let the vertices `0`, `1`, `2` of `G` be
pairwise adjacent. Suppose that in every closed walk of length `5` in `G` that does not stay in this
triangle one of the vertices can be replaced with a smaller one, and that the two homomorphisms
`pentagonTriangleHom ε` are joined in `Hom(C₅, G)`. Then `Hom(C₅, G)` is path-connected. -/
theorem pathConnectedSpace_pentagon (hn : 3 ≤ n)
    (hG : ∀ a b : Fin n, a.val < 3 → b.val < 3 → a ≠ b → G.Adj a b)
    (h : ∀ a b, G.Adj a b → ∀ c, G.Adj b c → ∀ d, G.Adj c d → ∀ e, G.Adj d e → G.Adj e a →
      PentagonStep G a b c d e)
    (h' : Joined (HomSp.ofRelHom ((firstTriangleHom hn hG).comp (pentagonTriangleHom true)))
      (HomSp.ofRelHom ((firstTriangleHom hn hG).comp (pentagonTriangleHom false)))) :
    PathConnectedSpace (HomSp (cycleGraph 5).Adj G.Adj) := by
  let i := firstTriangleHom hn hG
  -- the homomorphisms to the triangle
  have h3 (g : (cycleGraph 5).Adj →r (⊤ : SimpleGraph (Fin 3)).Adj) :
      Joined (HomSp.ofRelHom (i.comp g))
        (HomSp.ofRelHom (i.comp (pentagonTriangleHom true))) := by
    have key (g : (cycleGraph 5).Adj →r (⊤ : SimpleGraph (Fin 3)).Adj) :
        HomSp.map i (HomSp.ofRelHom g) = HomSp.ofRelHom (i.comp g) := by
      refine HomSp.eq_ofRelHom fun v w hw => ?_
      obtain ⟨u, hu, hu'⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (show HomK.push i _ w ≠ 0 from hw)
      rw [← (Finset.mem_filter.mp hu).2]
      exact congrArg i (HomSp.pt_ofRelHom_ne_zero.mp hu')
    obtain ⟨ε, hε⟩ := exists_joined_pentagonTriangleHom (HomSp.ofRelHom g)
    have := hε.map (HomSp.map i).continuous
    rw [key, key] at this
    cases ε
    · exact this.trans h'.symm
    · exact this
  -- all homomorphisms, by induction on the sum of the values
  have main (N : ℕ) : ∀ (a b c d e : Fin n) (h₀ : G.Adj a b) (h₁ : G.Adj b c) (h₂ : G.Adj c d)
      (h₃ : G.Adj d e) (h₄ : G.Adj e a), a.val + b.val + c.val + d.val + e.val = N →
      Joined (HomSp.ofRelHom (pentagonHom h₀ h₁ h₂ h₃ h₄))
        (HomSp.ofRelHom (i.comp (pentagonTriangleHom true))) := by
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro a b c d e h₀ h₁ h₂ h₃ h₄ hN
    have step {a' b' c' d' e' : Fin n} (h₀' : G.Adj a' b') (h₁' : G.Adj b' c') (h₂' : G.Adj c' d')
        (h₃' : G.Adj d' e') (h₄' : G.Adj e' a')
        (hlt : a'.val + b'.val + c'.val + d'.val + e'.val < N) (v : Fin 5)
        (hv : ∀ u, u ≠ v → pentagonHom h₀ h₁ h₂ h₃ h₄ u = pentagonHom h₀' h₁' h₂' h₃' h₄' u) :
        Joined (HomSp.ofRelHom (pentagonHom h₀ h₁ h₂ h₃ h₄))
          (HomSp.ofRelHom (i.comp (pentagonTriangleHom true))) :=
      (HomSp.joined_ofRelHom_of_eq_off v hv).trans (ih _ hlt _ _ _ _ _ h₀' h₁' h₂' h₃' h₄' rfl)
    rcases h a b h₀ c h₁ d h₂ e h₃ h₄ with ⟨ha, hb, hc, hd, he⟩ | ⟨w, hw⟩
    · have h3' : pentagonHom h₀ h₁ h₂ h₃ h₄ =
          i.comp (pentagonHom (G := (⊤ : SimpleGraph (Fin 3))) (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
            (c := ⟨c, hc⟩) (d := ⟨d, hd⟩) (e := ⟨e, he⟩)
            (fun h => h₀.ne (Fin.ext (Fin.mk.inj h))) (fun h => h₁.ne (Fin.ext (Fin.mk.inj h)))
            (fun h => h₂.ne (Fin.ext (Fin.mk.inj h))) (fun h => h₃.ne (Fin.ext (Fin.mk.inj h)))
            (fun h => h₄.ne (Fin.ext (Fin.mk.inj h)))) :=
        RelHom.ext fun v => by fin_cases v <;> rfl
      rw [h3']
      exact h3 _
    · rcases hw with ⟨hlt, h₅, h₆⟩ | ⟨hlt, h₅, h₆⟩ | ⟨hlt, h₅, h₆⟩ | ⟨hlt, h₅, h₆⟩ |
        ⟨hlt, h₅, h₆⟩ <;> rw [Fin.lt_def] at hlt
      · exact step h₆ h₁ h₂ h₃ h₅ (by omega) 0 fun u hu => by
          fin_cases u <;> first | rfl | exact absurd rfl hu
      · exact step h₅ h₆ h₂ h₃ h₄ (by omega) 1 fun u hu => by
          fin_cases u <;> first | rfl | exact absurd rfl hu
      · exact step h₀ h₅ h₆ h₃ h₄ (by omega) 2 fun u hu => by
          fin_cases u <;> first | rfl | exact absurd rfl hu
      · exact step h₀ h₁ h₅ h₆ h₄ (by omega) 3 fun u hu => by
          fin_cases u <;> first | rfl | exact absurd rfl hu
      · exact step h₀ h₁ h₂ h₅ h₆ (by omega) 4 fun u hu => by
          fin_cases u <;> first | rfl | exact absurd rfl hu
  refine HomSp.pathConnectedSpace_of_ofRelHom (i.comp (pentagonTriangleHom true)) fun f => ?_
  obtain ⟨a, b, c, d, e, h₀, h₁, h₂, h₃, h₄, rfl⟩ := exists_pentagonHom f
  exact main _ a b c d e h₀ h₁ h₂ h₃ h₄ rfl

/-! ### Homomorphisms from the pentagon to `K₄` -/

/-- **The space `Hom(C₅, K₄)` is path-connected.** -/
theorem pathConnectedSpace_pentagon_complete_four :
    PathConnectedSpace (HomSp (cycleGraph 5).Adj (⊤ : SimpleGraph (Fin 4)).Adj) := by
  refine pathConnectedSpace_pentagon (by decide) (fun _ _ _ _ h => h) (by decide +kernel) ?_
  have key {f g : (cycleGraph 5).Adj →r (⊤ : SimpleGraph (Fin 4)).Adj} (v : Fin 5)
      (h : ∀ u, u ≠ v → f u = g u) : Joined (HomSp.ofRelHom f) (HomSp.ofRelHom g) :=
    HomSp.joined_ofRelHom_of_eq_off v h
  let f₁ : (cycleGraph 5).Adj →r (⊤ : SimpleGraph (Fin 4)).Adj := ⟨![0, 3, 2, 0, 1], by decide⟩
  let f₂ : (cycleGraph 5).Adj →r (⊤ : SimpleGraph (Fin 4)).Adj := ⟨![0, 3, 1, 0, 1], by decide⟩
  let f₃ : (cycleGraph 5).Adj →r (⊤ : SimpleGraph (Fin 4)).Adj := ⟨![0, 3, 1, 0, 2], by decide⟩
  exact (((key (g := f₁) 1 (by decide)).trans (key (g := f₂) 2 (by decide))).trans
    (key (g := f₃) 4 (by decide))).trans (key 1 (by decide))

/-- The homology test with `C₅` gives the bound `4` for `K₄`. -/
theorem homologyTestBound_pentagon_complete_four :
    homologyTestBound (cycleGraph 5) (⊤ : SimpleGraph (Fin 4)) = 4 := by
  have hv := homologyVanishesBelow_one_iff.mpr pathConnectedSpace_pentagon_complete_four
  have h4 : (⊤ : SimpleGraph (Fin 4)).chromaticNumber = 4 := by
    rw [chromaticNumber_top, Fintype.card_fin]
    rfl
  exact (isStiefelWhitneyTestGraph_pentagon.homologyTestBound_eq_chromaticNumber hv
    (by rw [chromaticNumber_pentagon, h4]; rfl)).1.trans h4

end TopComb.HomComplex
