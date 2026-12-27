import N25.B.MapsO4

/-! # The list of the triangulations that the search leaves, in blocks of 128 (written by work/C/n25/mkall25.py), Init only

`HB b`: the triangulations `128 b, …, 128 b + 127`. -/

noncomputable section
namespace N25
/-- the number of triangulations; number 0 is the reference -/
abbrev nH : Nat := 340150
/-- the block `b` -/
abbrev HB : Nat → Nat := HBo4
end N25
end
