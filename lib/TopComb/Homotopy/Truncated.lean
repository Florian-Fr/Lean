module

public import TopComb.Homotopy.TruncatedAux
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph

@[expose] public section

/-!
# Maps into truncated spaces

`Truncated.IsType T r`: every homotopy group of `T` above degree `r` vanishes. [2609.10402, Lemma
20] (`Truncated.precomposition`): precomposition with an `(r + 1)`-connected map of CW types is a
bijection on homotopy classes of maps into an `r`-type.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`): `TopologicalFLM/Truncated.lean`.
-/

noncomputable section
open Metric Set Topology Topology.RelCWComplex TauCeti ContinuousMap
open scoped unitInterval Topology.Homotopy
namespace TopComb.Truncated
variable {T : Type*} [TopologicalSpace T] {r : ℕ}

theorem null_euclidean (h : IsType T r) {n : ℕ} (hn : r < n)
    (g : C(sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1,T)) : g.Nullhomotopic := by
  have : NeZero n := ⟨by omega⟩
  let y := g (sphereNorthPole n)
  let p : Ω^ (Fin n) T y := ⟨g.comp (cubeToSphere n),fun z hz => by simp [y,cubeToSphere_eq_sphereNorthPole_iff.2 hz]⟩
  have eq : GenLoop.toSphere p = g := by
    ext s; obtain ⟨z,rfl⟩ := cubeToSphere_surjective n s
    exact GenLoop.toSphere_cubeToSphere p z
  rw [← eq]
  exact (HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere p).mp (@Subsingleton.elim _ (h n hn y) _ _)

theorem null_boundary (h : IsType T r) {n : ℕ} (hn : r+2 ≤ n)
    (g : C(sphere (0 : Fin n → ℝ) 1,T)) : g.Nullhomotopic := by
  cases n with
  | zero => omega
  | succ n =>
    let f := EuclideanSpace.equiv (Fin (n+1)) ℝ
    let e := (f.unitBallHomeomorph.image (sphere 0 1)).trans
      (Homeomorph.setCongr f.image_unitBallHomeomorph_sphere)
    obtain ⟨y,hy⟩ := null_euclidean h (n := n) (by omega) (g.comp (e : C(_,_)))
    have hh := hy.comp (Homotopic.refl (e.symm : C(sphere (0 : Fin (n+1) → ℝ) 1,_)))
    refine ⟨y,?_⟩
    convert hh using 1 <;> ext <;> simp

variable {X : Type*} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]
abbrev sk (r : ℕ) : Set X := skeletonLT C (↑(r+1) : ℕ∞)
def inc (r : ℕ) : C(sk C r,C) :=
  ⟨fun x => ⟨x,(skeletonLT C _).subset_complex x.2⟩,by fun_prop⟩
theorem small_sk (r : ℕ) : Small (sk C r) r := by
  intro n ⟨i⟩
  have h : (n : ℕ∞) < ↑(r+1) := by simpa only [sk,skeletonLT_I,mem_ofPred_eq] using i.2
  exact Nat.le_of_lt_succ (by exact_mod_cast h)

theorem extend_sk (h : IsType T r) (f : C(sk C (r+1),T)) :
    ∃ g : C(C,T), g.comp (inc C (r+1)) = f := by
  obtain ⟨g,he⟩ := exists_extension_skeletonLT_of_nullhomotopic (C := C) (r+2)
    (fun _ hn _ => null_boundary h hn) f
  exact ⟨g,ContinuousMap.ext he⟩

theorem detect_sk (h : IsType T r) {f g : C(C,T)}
    (he : (f.comp (inc C r)).Homotopic (g.comp (inc C r))) : f.Homotopic g := by
  obtain ⟨F⟩ := he
  let E := skeletonLT C (↑(r+1) : ℕ∞)
  have hep := hasHomotopyExtensionProperty_skeletonLT (C := C) (r+1)
  obtain ⟨G,h0,hF⟩ := hep.exists_extension_of_isClosed hep.isClosed f
    (F.toContinuousMap.comp ⟨fun p => (p.1,⟨p.2.1,p.2.2⟩),by fun_prop⟩)
    (fun x => F.apply_zero _)
  let f' : C(C,T) := ⟨fun x => G (1,x),by fun_prop⟩
  have ff : f.Homotopic f' := ⟨⟨G,h0,fun _ => rfl⟩⟩
  have low (n : ℕ) (hn : Nonempty (@cell X _ C E E.relCWComplex n)) : r < n := by
    by_contra! hh
    apply (E.relCWComplexCellEquiv n hn.some).2
    simp only [E, skeletonLT_I, mem_ofPred_eq]
    exact_mod_cast Nat.lt_succ_of_le hh
  exact ff.trans (@agree T _ X _ _ C E E.relCWComplex r low h f' g
    (fun x hx => (hF 1 ⟨x,hx⟩).trans (F.apply_one _))).homotopic

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] (D : Set Y) [CWComplex D]
theorem into_sk (r : ℕ) (g : C(C,D)) :
    ∃ l : C(sk C r, sk D (r+1)), ((inc D (r+1)).comp l).Homotopic (g.comp (inc C r)) := by
  obtain ⟨g',hg,hg'⟩ := exists_homotopicRel_forall_mapsTo_skeletonLT
    (C := C) (fun n => {y : D | (y : Y) ∈ skeletonLT D n})
    (fun n g hg => exists_homotopicRel_mapsTo_skeletonLT_succ n g hg) g
    (by simp [MapsTo])
  let k := g'.comp (inc C r)
  have hh (x : sk C r) : (k x : Y) ∈ sk D (r+1) :=
    hg (r+2) (x := inc C r x) (skeletonLT_mono (C := C) (by exact_mod_cast (show r+1 ≤ r+2 by omega)) x.2)
  exact ⟨⟨fun x => ⟨k x,hh x⟩,(continuous_subtype_val.comp k.continuous).subtype_mk _⟩,
    hg'.homotopic.symm.comp (Homotopic.refl (inc C r))⟩

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {e : C(A,B)}

theorem cancel_model {A' : Type*} [TopologicalSpace A'] (a : A ≃ₕ A') {f g : C(A,T)}
    (hh : (f.comp a.invFun).Homotopic (g.comp a.invFun)) : f.Homotopic g := by
  have key (k : C(A,T)) : ((k.comp a.invFun).comp a.toFun).Homotopic k := by
    simpa only [comp_assoc,comp_id] using (Homotopic.refl k).comp a.left_inv
  exact (key f).symm.trans ((hh.comp (Homotopic.refl a.toFun)).trans (key g))

theorem precomp_surj [ha : CWType A] [hb : CWType B] (he : e.IsNConnected (r+1))
    (h : IsType T r) (f : C(A,T)) : ∃ g : C(B,T), (g.comp e).Homotopic f := by
  obtain ⟨X,_,_,C,_,⟨a⟩⟩ := ha.exists_homotopyEquiv
  obtain ⟨Y,_,_,D,_,⟨b⟩⟩ := hb.exists_homotopyEquiv
  let i := inc C r
  let j := inc D (r+1)
  obtain ⟨l,hl⟩ := lift_low he (small_sk D (r+1)) (b.invFun.comp j)
  obtain ⟨q,hq⟩ := extend_sk D h (f.comp l)
  obtain ⟨u,hu⟩ := into_sk C D r ((b.toFun.comp e).comp a.invFun)
  let v := a.invFun.comp i
  have key : (j.comp u).Homotopic (b.toFun.comp (e.comp v)) := hu
  have eq : (l.comp u).Homotopic v := by
    apply unique_low he (small_sk C r)
    have h₁ : (e.comp (l.comp u)).Homotopic (b.invFun.comp (j.comp u)) :=
      hl.comp (Homotopic.refl u)
    have h₂ : (b.invFun.comp (b.toFun.comp (e.comp v))).Homotopic (e.comp v) :=
      b.left_inv.comp (Homotopic.refl (e.comp v))
    exact h₁.trans (((Homotopic.refl b.invFun).comp key).trans h₂)
  refine ⟨q.comp b.toFun,cancel_model a (detect_sk C h ?_)⟩
  have h₁ := (Homotopic.refl q).comp key.symm
  rw [← comp_assoc q j, hq] at h₁
  exact h₁.trans ((Homotopic.refl f).comp eq)

theorem precomp_inj [hb : CWType B] (he : e.IsNConnected (r+1))
    (h : IsType T r) {f g : C(B,T)} (hh : (f.comp e).Homotopic (g.comp e)) : f.Homotopic g := by
  obtain ⟨Y,_,_,D,_,⟨b⟩⟩ := hb.exists_homotopyEquiv
  obtain ⟨l,hl⟩ := lift_low (he.mono (Nat.le_succ r)) (small_sk D r) (b.invFun.comp (inc D r))
  refine cancel_model b (detect_sk D h ?_)
  exact ((Homotopic.refl f).comp hl.symm).trans
    ((hh.comp (Homotopic.refl l)).trans ((Homotopic.refl g).comp hl))

/-- [2609.10402, Lemma 20]. Every map into an r-type descends along an (r+1)-connected
map of spaces of CW type, uniquely up to unbased homotopy. -/
theorem precomposition [CWType A] [CWType B] (he : e.IsNConnected (r+1))
    (h : IsType T r) (f : C(A,T)) :
    ∃ g : C(B,T), (g.comp e).Homotopic f ∧ ∀ g' : C(B,T), (g'.comp e).Homotopic f → g'.Homotopic g := by
  obtain ⟨g,hg⟩ := precomp_surj he h f
  exact ⟨g,hg,fun _ hh => precomp_inj he h (hh.trans hg.symm)⟩
end TopComb.Truncated
