import Mathlib

/-!
# The equal-angle triangle septic
Source: https://mathoverflow.net/questions/344874 (Hauke Reddmann)
Credit: @alan008

Identify the curve by an implicit equation and an exact real locus test.
The source asks for identification, mentioning Darboux as a guess. No
irreducibility or genericity assumption is imposed. The planar case is
included whenever all three rays exist.

Translate A to the origin. B and C are the two side vectors, E is the
foot, D = (E,h). Write t = DA². In cyclic order the squared ray lengths
are t, t+b, t+c and the opposite dot products are t+u, t+v, t+w.
Multiplying all three cosines by the same positive product DA DB DC
gives the three expressions in projects. This avoids division, retains
the signs and is equivalent to equal angles in [0,π].
-/

namespace OMA.S_mo_344874

abbrev Point := ℝ × ℝ

def dot (X Y : Point) := X.1 * Y.1 + X.2 * Y.2

structure Data where
  a : ℝ
  b : ℝ
  c : ℝ
  u : ℝ
  v : ℝ
  w : ℝ

def atFoot (B C E : Point) : Data :=
  let v := -dot E C
  let w := -dot E B
  ⟨dot E E, dot B B + 2*w, dot C C + 2*v, v+w+dot B C, v, w⟩

def rays (g : Data) (t : ℝ) : Prop :=
  0 < t ∧ 0 < t+g.b ∧ 0 < t+g.c

def projects (g : Data) : Prop :=
  ∃ h : ℝ, let t := g.a+h^2
           rays g t ∧
           (t+g.u)*Real.sqrt t = (t+g.v)*Real.sqrt (t+g.b) ∧
           (t+g.u)*Real.sqrt t = (t+g.w)*Real.sqrt (t+g.c)

structure Quad where
  a : ℝ
  b : ℝ
  c : ℝ

def Quad.eval (p : Quad) (t : ℝ) := p.a*t^2 + p.b*t + p.c

def equation (u v b : ℝ) : Quad :=
  ⟨2*(u-v)-b, u^2-v^2-2*b*v, -b*v^2⟩

-- Cross product of the two coefficient rows, in the order (K,N,D).
def pivot (p q : Quad) := p.a*q.b-q.a*p.b
def num (p q : Quad) := q.a*p.c-p.a*q.c
def minor (p q : Quad) := p.b*q.c-q.b*p.c

-- For atFoot the row entries have degrees at most 0, 2, 3 in E,
-- hence N² - K D has degree at most seven.
def septic (p q : Quad) := num p q ^ 2 - minor p q * pivot p q

def admissible (g : Data) (t : ℝ) : Prop :=
  g.a ≤ t ∧ rays g t ∧ 0 ≤ (t+g.u)*(t+g.v) ∧ 0 ≤ (t+g.u)*(t+g.w)

-- At a singular pivot, test both quadratic roots and the linear root.
def tryRoots (p : Quad) (accept : ℝ → Prop) : Prop :=
  (p.a ≠ 0 ∧
    (accept ((-p.b + Real.sqrt (p.b^2-4*p.a*p.c))/(2*p.a)) ∨
     accept ((-p.b - Real.sqrt (p.b^2-4*p.a*p.c))/(2*p.a)))) ∨
  (p.a = 0 ∧ p.b ≠ 0 ∧ accept (-p.c/p.b))

def sample (g : Data) := |g.a| + |g.b| + |g.c| + |g.u| + |g.v| + |g.w| + 1

/-- A planar test with no unknown height or angle. The sample covers
the case where both polynomial equations vanish identically. -/
def onCurve (g : Data) : Prop :=
  let p := equation g.u g.v g.b
  let q := equation g.u g.w g.c
  let test := fun t => admissible g t ∧ p.eval t = 0 ∧ q.eval t = 0
  septic p q = 0 ∧
    ((pivot p q ≠ 0 ∧ admissible g (num p q / pivot p q)) ∨
     (pivot p q = 0 ∧ (tryRoots p test ∨ tryRoots q test ∨ test (sample g))))

theorem main : ∀ B C E : Point, B.1*C.2 ≠ B.2*C.1 →
    (projects (atFoot B C E) ↔ onCurve (atFoot B C E)) := by
  sorry

end OMA.S_mo_344874
