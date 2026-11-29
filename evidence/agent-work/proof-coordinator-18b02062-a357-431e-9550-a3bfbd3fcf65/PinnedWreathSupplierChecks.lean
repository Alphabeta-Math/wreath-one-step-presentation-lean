import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Group
/- SOURCE WreathProofs.WreathCubicRelation; origin=root; SHA256 b26c99340a1b1c8d6183c5b82446ac0c3e66b408d2586f810431bba1ba390d52
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/lean/WreathProofs/WreathCubicRelation.lean
   Complete non-import/non-audit body retained; scoped module wrapper below. -/
section

/- English: For every finite group H, over any commutative semiring k in k[H wreath C2], let
 t = sum_h (h,h^-1;swap), and let kappa be the sum over ordered pairs
 (u,v) of (1,u*v*u^-1*v^-1;identity). Then t^3 = kappa*t.
 The proof reindexes the triple expansion by the explicit group-word bijection
 (a,b,c) -> (h=a*b^-1*c,u=a^-1*b,v=h^-1*a).
-/
noncomputable section
namespace WreathCubic
abbrev C2 := Multiplicative (ZMod 2)
def z : C2 := Multiplicative.ofAdd 1
lemma zz : z*z=1 := by decide
lemma zi : z⁻¹=z := by decide
lemma zn : z≠1 := by decide
lemma c2_cases (q : C2) : q=1 ∨ q=z := by
  have hv : (Multiplicative.toAdd q).val < 2 := (Multiplicative.toAdd q).val_lt
  have h : (Multiplicative.toAdd q).val=0 ∨ (Multiplicative.toAdd q).val=1 := by omega
  rcases h with h | h
  · left
    change Multiplicative.toAdd q = 0
    apply ZMod.val_injective 2
    simpa using h
  · right
    change Multiplicative.toAdd q = 1
    apply ZMod.val_injective 2
    simpa [ZMod.val_one_eq_one_mod] using h

variable {H : Type*} [Group H]
variable {k : Type*} [CommSemiring k]
abbrev W (H : Type*) [Group H] := RegularWreathProduct H C2
def term (h : H) : W H := ⟨fun q => if q=1 then h else h⁻¹,z⟩
def right (h : H) : W H := ⟨fun q => if q=1 then 1 else h,1⟩
def comm (u v : H) : H := u*v*u⁻¹*v⁻¹

def rightHom : H →* W H where
  toFun := right
  map_one' := by ext q <;> simp [right]
  map_mul' a b := by
    ext q <;> simp [right,RegularWreathProduct.mul_left]
    split <;> simp_all

def rightAlg : MonoidAlgebra k H →ₐ[k] MonoidAlgebra k (W H) :=
  MonoidAlgebra.mapDomainAlgHom k k rightHom

@[simp] lemma rightAlg_single (h : H) (r : k) :
    rightAlg (MonoidAlgebra.single h r) = MonoidAlgebra.single (right h) r := by
  simp [rightAlg,MonoidAlgebra.mapDomainAlgHom,rightHom]

lemma triple_word (h u v : H) :
    term (h*v) * term (h*v*u) * term (h*v*u*v⁻¹) =
      right (comm u v) * term h := by
  ext q
  · rcases c2_cases q with rfl | rfl <;>
      simp [term,right,comm,RegularWreathProduct.mul_left,zz,zi,zn] <;> group
  · simp [term,right,RegularWreathProduct.mul_right,zz]

def indexEquiv : (H × H × H) ≃ (H × H × H) where
  toFun x := (x.1*x.2.2,x.1*x.2.2*x.2.1,x.1*x.2.2*x.2.1*x.2.2⁻¹)
  invFun x :=
    let h := x.1*x.2.1⁻¹*x.2.2
    (h,x.1⁻¹*x.2.1,h⁻¹*x.1)
  left_inv x := by rcases x with ⟨h,u,v⟩; dsimp; ext <;> group
  right_inv x := by rcases x with ⟨a,b,c⟩; dsimp; ext <;> group

variable [Fintype H]
abbrev R := MonoidAlgebra k (W H)
def T : R (k:=k) (H:=H) := ∑ h : H, MonoidAlgebra.single (term h) 1
def K : R (k:=k) (H:=H) := ∑ u : H, ∑ v : H, MonoidAlgebra.single (right (comm u v)) 1
def kappa : MonoidAlgebra k H := ∑ u : H, ∑ v : H, MonoidAlgebra.single (comm u v) 1

lemma K_eq_rightAlg : K (k:=k) (H:=H) = rightAlg (kappa (k:=k) (H:=H)) := by
  simp [K,kappa,map_sum]

theorem cubic : T (k:=k) (H:=H)^3 = K (k:=k) (H:=H) * T (k:=k) (H:=H) := by
  classical
  have reindex :
      (∑ a : H, ∑ b : H, ∑ c : H,
        (MonoidAlgebra.single (term a * term b * term c) 1 : R (k:=k) (H:=H))) =
      (∑ h : H, ∑ u : H, ∑ v : H,
        (MonoidAlgebra.single (term (h*v) * term (h*v*u) * term (h*v*u*v⁻¹)) 1 : R (k:=k) (H:=H))) := by
    have h := Equiv.sum_comp (indexEquiv (H:=H))
      (fun x : H × H × H => (MonoidAlgebra.single (term x.1 * term x.2.1 * term x.2.2) 1 : R (k:=k) (H:=H)))
    simpa [Fintype.sum_prod_type,indexEquiv] using h.symm
  calc
    T^3 = ∑ a : H, ∑ b : H, ∑ c : H,
        (MonoidAlgebra.single (term a * term b * term c) 1 : R (k:=k) (H:=H)) := by
      simp [T,pow_succ,Finset.sum_mul,Finset.mul_sum,MonoidAlgebra.single_mul_single]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2
        ext b
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = ∑ h : H, ∑ u : H, ∑ v : H,
        (MonoidAlgebra.single (term (h*v) * term (h*v*u) * term (h*v*u*v⁻¹)) 1 : R (k:=k) (H:=H)) := reindex
    _ = ∑ h : H, ∑ u : H, ∑ v : H,
        (MonoidAlgebra.single (right (comm u v) * term h) 1 : R (k:=k) (H:=H)) := by
      simp only [triple_word]
    _ = K*T := by
      simp only [K,T,Finset.sum_mul,Finset.mul_sum,MonoidAlgebra.single_mul_single,one_mul]

end WreathCubic

theorem WreathCubicRelation {k H : Type*} [CommSemiring k] [Group H] [Fintype H] :
    (WreathCubic.T (k:=k) (H:=H)) ^ 3 =
      WreathCubic.rightAlg (WreathCubic.kappa (k:=k) (H:=H)) * WreathCubic.T := by
  rw [← WreathCubic.K_eq_rightAlg]
  exact WreathCubic.cubic

end
end
/- SOURCE WreathProofs.WreathDoubleCosetRecursion; origin=root; SHA256 14aaf362fb99e1ca99393b0f7c888c98a3df8ee07313d64217ca04a6cf3d56c6
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/lean/WreathProofs/WreathDoubleCosetRecursion.lean
   Complete non-import/non-audit body retained; scoped module wrapper below. -/
section

noncomputable section
namespace WreathDoubleCoset
open WreathCubic
variable {H : Type*} [Group H]

/-- English: The tower embeds H as the first root branch. -/
def first : H →* W H where
  toFun h := ⟨fun q => if q=1 then h else 1,1⟩
  map_one' := by ext q <;> simp
  map_mul' a b := by
    ext q <;> simp [RegularWreathProduct.mul_left]
    split <;> simp_all

/-- English: Root coordinates (a,b;epsilon) of H wreath C2. -/
def coords (a b : H) (e : C2) : W H := ⟨fun q => if q=1 then a else b,e⟩

@[simp] theorem coords_first (a b : H) (e : C2) : (coords a b e).left 1 = a := by
  simp [coords]
@[simp] theorem coords_second (a b : H) (e : C2) : (coords a b e).left z = b := by
  simp [coords,zn]
@[simp] theorem coords_right (a b : H) (e : C2) : (coords a b e).right = e := rfl

theorem coords_eta (w : W H) : coords (w.left 1) (w.left z) w.right = w := by
  ext q
  · rcases c2_cases q with rfl | rfl <;> simp
  · rfl

theorem coords_injective {a b c d : H} {e f : C2} :
    coords a b e = coords c d f ↔ a=c ∧ b=d ∧ e=f := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun w : W H => w.left 1) h,
      by simpa using congrArg (fun w : W H => w.left z) h,
      congrArg RegularWreathProduct.right h⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl

end WreathDoubleCoset
end
end
/- SOURCE WreathProofs.WreathPartialConjugationOrbits; origin=root; SHA256 2a4a440b6d495beff8747e64b096b65eb202045bc89db903b6f7b6384a49d54a
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/lean/WreathProofs/WreathPartialConjugationOrbits.lean
   Complete non-import/non-audit body retained; scoped module wrapper below. -/
section

noncomputable section
namespace WreathPartialOrbits
open WreathCubic
variable {H : Type*} [Group H]

/- English: The previous-level group embeds into the first coordinate of its
regular wreath product with C2. Evaluation at the identity coordinate proves injectivity. -/
def left (h : H) : W H := ⟨fun q => if q=1 then h else 1,1⟩
def leftHom : H →* W H where
  toFun := left
  map_one' := by ext q <;> simp [left]
  map_mul' x y := by
    ext q
    · by_cases hq : q=1 <;> simp [left,RegularWreathProduct.mul_left,hq]
    · simp [left]
lemma leftHom_injective : Function.Injective (leftHom (H:=H)) := by
  intro x y h
  have hh := congrArg (fun w : W H => w.left 1) h
  simpa [leftHom,left] using hh

def coord (a b : H) (e : C2) : W H := ⟨fun q => if q=1 then a else b,e⟩
lemma conj_even (h a b : H) :
    left h * coord a b 1 * (left h)⁻¹ = coord (h*a*h⁻¹) b 1 := by
  ext q
  · rcases c2_cases q with rfl | rfl <;>
      simp [left,coord,RegularWreathProduct.mul_left,RegularWreathProduct.inv_left,zn]
  · simp [left,coord]
lemma conj_odd (h a b : H) :
    left h * coord a b z * (left h)⁻¹ = coord (h*a) (b*h⁻¹) z := by
  ext q
  · rcases c2_cases q with rfl | rfl <;>
      simp [left,coord,RegularWreathProduct.mul_left,RegularWreathProduct.inv_left,zn,zi,zz]
  · simp [left,coord]

end WreathPartialOrbits
end
end
/- SOURCE WreathProofs.WreathConjugacyClasses; origin=root; SHA256 16a9a14311a40d9d73a60c793d512e3896f4a4254f0be3f8235bd96c4946fa7c
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/lean/WreathProofs/WreathConjugacyClasses.lean
   Complete non-import/non-audit body retained; scoped module wrapper below. -/
section
noncomputable section
namespace WreathConjugacy
open WreathCubic WreathPartialOrbits
variable {H : Type*} [Group H]

/- English: These four identities are the actual wreath conjugation formulas,
for an even/odd conjugator and an even/odd input, respectively. -/
lemma even_even (x y a b : H) :
    coord x y 1*coord a b 1*(coord x y 1)⁻¹=coord (x*a*x⁻¹) (y*b*y⁻¹) 1 := by
  ext q
  · rcases c2_cases q with rfl | rfl <;> simp [coord,RegularWreathProduct.mul_left,RegularWreathProduct.inv_left,zn]
  · simp [coord]
lemma odd_even (x y a b : H) :
    coord x y z*coord a b 1*(coord x y z)⁻¹=coord (x*b*x⁻¹) (y*a*y⁻¹) 1 := by
  ext q
  · rcases c2_cases q with rfl | rfl <;> simp [coord,RegularWreathProduct.mul_left,RegularWreathProduct.inv_left,zn,zi,zz]
  · simp [coord,zz,zi]
lemma even_odd (x y a b : H) :
    coord x y 1*coord a b z*(coord x y 1)⁻¹=coord (x*a*y⁻¹) (y*b*x⁻¹) z := by
  ext q
  · rcases c2_cases q with rfl | rfl <;> simp [coord,RegularWreathProduct.mul_left,RegularWreathProduct.inv_left,zn,zi,zz]
  · simp [coord]
lemma odd_odd (x y a b : H) :
    coord x y z*coord a b z*(coord x y z)⁻¹=coord (x*b*y⁻¹) (y*a*x⁻¹) z := by
  ext q
  · rcases c2_cases q with rfl | rfl <;> simp [coord,RegularWreathProduct.mul_left,RegularWreathProduct.inv_left,zn,zi,zz]
  · simp [coord,zz,zi]

end WreathConjugacy
end
end
#check WreathCubic.rightAlg_single
#check WreathDoubleCoset.coords_injective
#check WreathPartialOrbits.leftHom_injective
#check WreathPartialOrbits.conj_odd
#check WreathConjugacy.even_odd
#check WreathConjugacy.odd_odd
#print axioms WreathCubicRelation
