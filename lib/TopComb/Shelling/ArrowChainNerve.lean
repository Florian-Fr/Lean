module

public import TopComb.AcyclicCat.Stack
public import TopComb.Shelling.ArrowChain
public import TopComb.Shelling.RankSelection

/-!
# Chains of arrows and simplices of the nerve

Let `C` be an acyclic category with an initial object `s` and a terminal object `t`, and let
`C ∖ {s, t}` be the full subcategory of the other objects. A nondegenerate simplex
`x₀ ⟶ ⋯ ⟶ xₙ` of the nerve of `C ∖ {s, t}` is the same as the chain `s ⟶ x₀ ⟶ ⋯ ⟶ xₙ ⟶ t` of
`n + 2` arrows (`TopComb.AcyclicCat.nerveChain`), and the faces of a simplex correspond to the
coarsenings of the chain (`TopComb.AcyclicCat.refines_nerveChain_iff`). The maximal simplices
correspond to the saturated chains from `s` to `t`; the simplex of a chain `c` is
`TopComb.AcyclicCat.chainSimplex`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 12.2.4, pp. 223–224.
-/

@[expose] public section

open CategoryTheory Opposite SSet

universe v u

namespace TopComb.AcyclicCat

open ArrowChain

variable {C : Type u} [Category.{v} C] {s t : C}

/-! ### Chains from functors -/

/-- The chain `G₀ ⟶ ⋯ ⟶ Gₙ ⟶ t` of a sequence `G` of composable arrows and an arrow `f` from its
last object to `t`. -/
def toChain : (n : ℕ) → (G : ComposableArrows C n) →
    (∀ i : Fin n, G.obj i.castSucc ≠ G.obj i.succ) →
    (f : G.obj (Fin.last n) ⟶ t) → G.obj (Fin.last n) ≠ t → ArrowChain (G.obj 0) t
  | 0, _, _, f, hf => single f hf
  | n + 1, G, hG, f, hf => cons (G.map (homOfLE (Fin.zero_le (Fin.succ 0)))) (hG 0)
      (toChain n (Fin.succFunctor (n + 1) ⋙ G) (fun i => hG i.succ) f hf)

theorem mem_objs_toChain {n : ℕ} {G : ComposableArrows C n}
    {hG : ∀ i : Fin n, G.obj i.castSucc ≠ G.obj i.succ} {f : G.obj (Fin.last n) ⟶ t}
    {hf : G.obj (Fin.last n) ≠ t} {y : C} :
    y ∈ (toChain n G hG f hf).objs ↔ (∃ i : Fin n, G.obj i.succ = y) ∨ y = t := by
  induction n with
  | zero =>
    refine List.mem_singleton.trans (or_iff_right ?_).symm
    rintro ⟨i, -⟩
    exact i.elim0
  | succ n ih =>
    refine List.mem_cons.trans ?_
    refine (or_congr_right ih).trans (or_assoc.symm.trans (or_congr_left ⟨?_, ?_⟩))
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨i.succ, rfl⟩
    · rintro ⟨i, rfl⟩
      induction i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ i => exact Or.inr ⟨i, rfl⟩

theorem length_toChain {n : ℕ} {G : ComposableArrows C n}
    {hG : ∀ i : Fin n, G.obj i.castSucc ≠ G.obj i.succ} {f : G.obj (Fin.last n) ⟶ t}
    {hf : G.obj (Fin.last n) ≠ t} : (toChain n G hG f hf).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + 1) ih

/-- Every chain to `t` arises from a functor. -/
theorem exists_toChain_eq [IsAcyclicCat C] {x : C} (hx : x ≠ t) (p : ArrowChain x t) :
    ∃ (n : ℕ) (G : ComposableArrows C n) (hG : ∀ i : Fin n, G.obj i.castSucc ≠ G.obj i.succ)
      (f : G.obj (Fin.last n) ⟶ t) (hf : G.obj (Fin.last n) ≠ t),
      (⟨x, p⟩ : Σ x, ArrowChain x t) = ⟨G.obj 0, toChain n G hG f hf⟩ := by
  induction p with
  | nil => exact (hx rfl).elim
  | @cons x y t g hg p ih =>
    by_cases hy : y = t
    · subst hy
      obtain rfl := p.eq_nil
      exact ⟨0, ComposableArrows.mk₀ x, fun i => i.elim0, g, hg, rfl⟩
    · obtain ⟨n, G, hG, f, hf, h⟩ := ih hy
      obtain ⟨rfl, h⟩ := Sigma.mk.inj h
      obtain rfl := eq_of_heq h
      exact ⟨n + 1, ComposableArrows.precomp G g, Fin.cases hg hG, f, hf, rfl⟩

/-- The functor is determined by the chain. -/
theorem toChain_injective {n m : ℕ} {G : ComposableArrows C n} {H : ComposableArrows C m}
    {hG : ∀ i : Fin n, G.obj i.castSucc ≠ G.obj i.succ}
    {hH : ∀ i : Fin m, H.obj i.castSucc ≠ H.obj i.succ}
    {f : G.obj (Fin.last n) ⟶ t} {hf : G.obj (Fin.last n) ≠ t}
    {g : H.obj (Fin.last m) ⟶ t} {hg : H.obj (Fin.last m) ≠ t}
    (h : (⟨G.obj 0, toChain n G hG f hf⟩ : Σ x, ArrowChain x t) = ⟨H.obj 0, toChain m H hH g hg⟩) :
    (⟨n, G⟩ : Σ n, ComposableArrows C n) = ⟨m, H⟩ := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact congrArg (Sigma.mk 0) (ComposableArrows.ext₀ (congrArg Sigma.fst h))
    | succ m =>
      have := congrArg (fun p : Σ x, ArrowChain x t => p.2.length) h
      simp only [length_toChain] at this
      omega
  | succ n ih =>
    cases m with
    | zero =>
      have := congrArg (fun p : Σ x, ArrowChain x t => p.2.length) h
      simp only [length_toChain] at this
      omega
    | succ m =>
      obtain ⟨G, x, k, rfl⟩ := ComposableArrows.precomp_surjective G
      obtain ⟨H, y, l, rfl⟩ := ComposableArrows.precomp_surjective H
      obtain ⟨h₁, h₂⟩ := Sigma.mk.inj h
      have h₁ : x = y := h₁
      subst h₁
      obtain ⟨h₃, h₄, h₅⟩ := cons.inj (eq_of_heq h₂)
      have h₆ := ih (G := G) (H := H) (hG := fun i => hG i.succ) (hH := fun i => hH i.succ)
        (f := f) (hf := hf) (g := g) (hg := hg) (Sigma.ext h₃ h₅)
      obtain ⟨rfl, h₇⟩ := Sigma.mk.inj h₆
      obtain rfl := eq_of_heq h₇
      obtain rfl : k = l := eq_of_heq h₄
      rfl

variable [IsAcyclicCat C]

/-- Restriction to a face: if `H` arises from `G` along the strictly monotone map `φ`, the chain of
`G` is refined by the chain of `H`, up to the part before `φ 0`. -/
theorem exists_toChain_refines (ht : Limits.IsTerminal t) {n m : ℕ} {G : ComposableArrows C n}
    {hG : ∀ i : Fin n, G.obj i.castSucc ≠ G.obj i.succ} {f : G.obj (Fin.last n) ⟶ t}
    {hf : G.obj (Fin.last n) ≠ t} {φ : Fin (m + 1) → Fin (n + 1)} (hφ : StrictMono φ)
    {hH : ∀ i : Fin m, (hφ.monotone.functor ⋙ G).obj i.castSucc ≠
      (hφ.monotone.functor ⋙ G).obj i.succ}
    {g : (hφ.monotone.functor ⋙ G).obj (Fin.last m) ⟶ t}
    {hg : (hφ.monotone.functor ⋙ G).obj (Fin.last m) ≠ t} :
    ∃ (a : ArrowChain (G.obj 0) (G.obj (φ 0))) (b : ArrowChain (G.obj (φ 0)) t),
      toChain n G hG f hf = a ++ b ∧ a.comp = G.map (homOfLE (Fin.zero_le _)) ∧
        b.Refines (toChain m (hφ.monotone.functor ⋙ G) hH g hg) := by
  induction n generalizing m with
  | zero =>
    obtain rfl : m = 0 := by
      have := Fintype.card_le_of_injective φ hφ.injective
      simp only [Fintype.card_fin] at this
      omega
    obtain rfl : φ = fun _ => 0 := funext fun i => Fin.fin_one_eq_zero _
    refine ⟨nil _, single f hf, rfl, (IsAcyclicCat.end_eq_id _).symm, ?_⟩
    exact refines_single.mpr (ht.hom_ext _ _)
  | succ n ih =>
    by_cases h₀ : φ 0 = 0
    · cases m with
      | zero =>
        obtain rfl : φ = fun _ => 0 := funext fun i => by rw [Fin.fin_one_eq_zero i, h₀]
        refine ⟨nil _, _, rfl, (IsAcyclicCat.end_eq_id _).symm, ?_⟩
        exact refines_single.mpr (ht.hom_ext _ _)
      | succ m =>
        obtain ⟨ψ, rfl⟩ : ∃ ψ : Fin (m + 1) → Fin (n + 1),
            φ = Fin.cases (motive := fun _ => Fin (n + 2)) 0 fun i => (ψ i).succ := by
          have h : ∀ i : Fin (m + 1), ∃ j : Fin (n + 1), j.succ = φ i.succ := fun i =>
            Fin.exists_succ_eq.mpr (Fin.pos_iff_ne_zero.mp ((Fin.zero_le _).trans_lt
              (hφ i.succ_pos)))
          choose ψ hψ using h
          refine ⟨ψ, funext fun i => ?_⟩
          induction i using Fin.cases with
          | zero => exact h₀
          | succ i => exact (hψ i).symm
        have hψ : StrictMono ψ := fun i j hij =>
          Fin.succ_lt_succ_iff.mp (hφ (Fin.succ_lt_succ_iff.mpr hij))
        obtain ⟨a, b, hab, ha, hb⟩ :=
          ih (G := Fin.succFunctor (n + 1) ⋙ G) (hG := fun i => hG i.succ)
          (f := f) (hf := hf) hψ (hH := fun i => hH i.succ) (g := g) (hg := hg)
        refine ⟨nil _, _, rfl, (IsAcyclicCat.end_eq_id _).symm, ?_⟩
        refine refines_cons.mpr ⟨cons (G.map (homOfLE (Fin.zero_le (Fin.succ 0)))) (hG 0) a, b,
          congrArg (cons _ _) hab, ?_, hb⟩
        exact (congrArg (G.map _ ≫ ·) ha).trans (G.map_comp _ _).symm
    · obtain ⟨ψ, rfl⟩ : ∃ ψ : Fin (m + 1) → Fin (n + 1), φ = fun i => (ψ i).succ := by
        have h : ∀ i, ∃ j : Fin (n + 1), j.succ = φ i := fun i =>
          Fin.exists_succ_eq.mpr (Fin.pos_iff_ne_zero.mp ((Fin.pos_iff_ne_zero.mpr h₀).trans_le
            (hφ.monotone (Fin.zero_le i))))
        choose ψ hψ using h
        exact ⟨ψ, funext fun i => (hψ i).symm⟩
      have hψ : StrictMono ψ := fun i j hij => Fin.succ_lt_succ_iff.mp (hφ hij)
      obtain ⟨a, b, hab, ha, hb⟩ := ih (G := Fin.succFunctor (n + 1) ⋙ G) (hG := fun i => hG i.succ)
        (f := f) (hf := hf) hψ (hH := hH) (g := g) (hg := hg)
      refine ⟨cons (G.map (homOfLE (Fin.zero_le (Fin.succ 0)))) (hG 0) a, b,
        congrArg (cons _ _) hab, ?_, hb⟩
      exact (congrArg (G.map _ ≫ ·) ha).trans (G.map_comp _ _).symm

/-! ### The chain of a simplex -/

section Nerve

open scoped Simplicial

variable (hs : Limits.IsInitial s) (ht : Limits.IsTerminal t)

/-- The objects of a simplex of the nerve of `C ∖ {s, t}`, as a functor to `C`. -/
def innerFunctor (x : (nerve (Deletion C {s, t})).N) : ComposableArrows C x.dim :=
  (x.simplex : Fin (x.dim + 1) ⥤ Deletion C {s, t}) ⋙ ObjectProperty.ι _

omit [IsAcyclicCat C] in
theorem innerFunctor_obj_ne (x : (nerve (Deletion C {s, t})).N) (i : Fin (x.dim + 1)) :
    (innerFunctor x).obj i ≠ s ∧ (innerFunctor x).obj i ≠ t :=
  not_or.mp ((x.simplex : Fin (x.dim + 1) ⥤ Deletion C {s, t}).obj i).property

theorem innerFunctor_succ_ne (x : (nerve (Deletion C {s, t})).N) (i : Fin x.dim) :
    (innerFunctor x).obj i.castSucc ≠ (innerFunctor x).obj i.succ := fun h =>
  (mem_nonDegenerate_iff_ne x.simplex).mp x.nonDegenerate i (ObjectProperty.FullSubcategory.ext h)

/-- The chain `s ⟶ x₀ ⟶ ⋯ ⟶ xₙ ⟶ t` of a nondegenerate simplex `x₀ ⟶ ⋯ ⟶ xₙ` of the nerve of
`C ∖ {s, t}`. -/
def nerveChain (x : (nerve (Deletion C {s, t})).N) : ArrowChain s t :=
  cons (hs.to _) (innerFunctor_obj_ne x 0).1.symm (toChain x.dim (innerFunctor x)
    (innerFunctor_succ_ne x) (ht.from _) (innerFunctor_obj_ne x _).2)

/-- The objects of the chain of a simplex are the vertices of the simplex and `t`. -/
theorem mem_objs_nerveChain {x : (nerve (Deletion C {s, t})).N} {y : C} :
    y ∈ (nerveChain hs ht x).objs ↔ (∃ i, (innerFunctor x).obj i = y) ∨ y = t := by
  refine List.mem_cons.trans ((or_congr_right mem_objs_toChain).trans (or_assoc.symm.trans
    (or_congr_left ⟨?_, ?_⟩)))
  · rintro (rfl | ⟨i, rfl⟩)
    exacts [⟨0, rfl⟩, ⟨i.succ, rfl⟩]
  · rintro ⟨i, rfl⟩
    induction i using Fin.cases with
    | zero => exact Or.inl rfl
    | succ i => exact Or.inr ⟨i, rfl⟩

theorem length_nerveChain (x : (nerve (Deletion C {s, t})).N) :
    (nerveChain hs ht x).length = x.dim + 2 :=
  congrArg (· + 1) length_toChain

/-- The vertices of a simplex, as objects of the chain. -/
theorem mem_vert_iff_mem_objs {x : (nerve (Deletion C {s, t})).N}
    {c : (nerve (Deletion C {s, t})) _⦋0⦌} :
    c ∈ (nFaceLabeling (nerve (Deletion C {s, t}))).vert x ↔
      (c.obj 0).obj ∈ (nerveChain hs ht x).objs := by
  refine mem_vert_nerve.trans (Iff.trans ?_ (mem_objs_nerveChain hs ht).symm)
  refine Iff.trans ?_ (or_iff_left fun h => (c.obj 0).property (Or.inr h)).symm
  exact exists_congr fun i => ⟨fun h => congrArg ObjectProperty.FullSubcategory.obj h,
    fun h => ObjectProperty.FullSubcategory.ext h⟩

theorem nerveChain_injective : Function.Injective (nerveChain hs ht) := by
  intro x y h
  obtain ⟨h₁, -, h₂⟩ := cons.inj h
  have h₃ := toChain_injective (Sigma.ext h₁ h₂)
  obtain ⟨n, ⟨x, hx⟩, rfl⟩ := x.mk_surjective
  obtain ⟨m, ⟨y, hy⟩, rfl⟩ := y.mk_surjective
  obtain ⟨h₄, h₅⟩ := Sigma.mk.inj h₃
  obtain rfl : n = m := h₄
  obtain rfl := comp_ι_injective _ (eq_of_heq h₅)
  rfl

/-- A chain of at least two arrows from `s` to `t` is the chain of a simplex. -/
theorem exists_nerveChain_eq {c : ArrowChain s t} (hc : 2 ≤ c.length) :
    ∃ x, nerveChain hs ht x = c := by
  cases c with
  | nil => simp at hc
  | @cons _ y _ f hf c =>
    have hy : y ≠ t := by
      rintro rfl
      rw [c.eq_nil] at hc
      simp at hc
    obtain ⟨n, G, hG, g, hg, h⟩ := exists_toChain_eq hy c
    obtain ⟨rfl, h⟩ := Sigma.mk.inj h
    obtain rfl := eq_of_heq h
    have hp : ∀ i, G.obj i ∉ ({s, t} : Set C) := by
      rintro i (h | h)
      · exact hf (IsAcyclicCat.obj_eq f (G.map (homOfLE (Fin.zero_le i)) ≫ eqToHom h))
      · exact hg (IsAcyclicCat.obj_eq g (eqToHom h.symm ≫ G.map (homOfLE (Fin.le_last i))))
    have hx : (ObjectProperty.lift _ G hp : Fin (n + 1) ⥤ Deletion C {s, t}) ∈
        (nerve (Deletion C {s, t})).nonDegenerate n :=
      (mem_nonDegenerate_iff_ne (C := Deletion C {s, t}) (n := n) _).mpr fun i h =>
        hG i (congrArg ObjectProperty.FullSubcategory.obj h)
    refine ⟨N.mk (X := nerve (Deletion C {s, t})) (n := n) _ hx, ?_⟩
    obtain rfl : hs.to _ = f := hs.hom_ext _ _
    obtain rfl : ht.from _ = g := ht.hom_ext _ _
    rfl

/-- **Faces and coarsenings.** A simplex `x` is a face of `y` if and only if the chain of `y`
refines the chain of `x`. -/
theorem refines_nerveChain_iff {x y : (nerve (Deletion C {s, t})).N} :
    (nerveChain hs ht y).Refines (nerveChain hs ht x) ↔ x ≤ y := by
  have key : ∀ {x y : (nerve (Deletion C {s, t})).N}, x ≤ y →
      (nerveChain hs ht y).Refines (nerveChain hs ht x) := by
    intro x y h
    obtain ⟨n, ⟨x, hx⟩, rfl⟩ := x.mk_surjective
    obtain ⟨m, ⟨y, hy⟩, rfl⟩ := y.mk_surjective
    obtain ⟨φ, hφ, rfl⟩ : ∃ (φ : ⦋n⦌ ⟶ ⦋m⦌) (_ : Mono φ),
        (nerve (Deletion C {s, t})).map φ.op y = x := N.le_iff_exists_mono.mp h
    have hφ' : StrictMono φ.toOrderHom := φ.toOrderHom.monotone.strictMono_of_injective
      (SimplexCategory.mono_iff_injective.mp hφ)
    obtain ⟨a, b, hab, -, hb⟩ := exists_toChain_refines ht
      (G := (y : Fin (m + 1) ⥤ Deletion C {s, t}) ⋙ ObjectProperty.ι _)
      (hG := innerFunctor_succ_ne (N.mk y hy)) (f := ht.from _)
      (hf := (innerFunctor_obj_ne (N.mk y hy) _).2) hφ'
      (hH := innerFunctor_succ_ne (N.mk _ hx)) (g := ht.from _)
      (hg := (innerFunctor_obj_ne (N.mk _ hx) _).2)
    exact refines_cons.mpr ⟨cons (hs.to _) (innerFunctor_obj_ne (N.mk y hy) 0).1.symm a, b,
      congrArg (cons _ _) hab, hs.hom_ext _ _, hb⟩
  refine ⟨fun h => ?_, key⟩
  let L := nFaceLabeling (nerve (Deletion C {s, t}))
  have hv : L.vert x ⊆ L.vert y := fun c hc =>
    (mem_vert_iff_mem_objs hs ht).mpr (h.objs_subset ((mem_vert_iff_mem_objs hs ht).mp hc))
  have hle := FaceLabeling.faceOn_le (L := L) (L.vert_nonempty x) hv
  suffices e : L.faceOn y _ (L.vert_nonempty x) hv = x from e ▸ hle
  refine nerveChain_injective hs ht ((key hle).eq_of_objs h fun z => ?_)
  rw [mem_objs_nerveChain, mem_objs_nerveChain]
  refine or_congr_left ?_
  have hz : ∀ w : (nerve (Deletion C {s, t})).N, (∃ i, (innerFunctor w).obj i = z) ↔
      ∃ c ∈ L.vert w, (c.obj 0).obj = z := fun w => by
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨ComposableArrows.mk₀ ((w.simplex : Fin (w.dim + 1) ⥤ Deletion C {s, t}).obj i),
        mem_vert_nerve.mpr ⟨i, rfl⟩, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨i, hi⟩ := mem_vert_nerve.mp hc
      exact ⟨i, congrArg ObjectProperty.FullSubcategory.obj hi⟩
  rw [hz, hz, FaceLabeling.vert_faceOn]

end Nerve

end TopComb.AcyclicCat
