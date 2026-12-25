# The library

Ordinary Gabbro text, brought into a program by `use std.list.List;`. Nothing here is known to the compiler: a program
could hold any of these modules itself. What the compiler must know belongs to the language and needs no `use`
([SYNTAX.md](../dokumente/SYNTAX.md), sections 5 and 23.1).

| Module | It gives | It needs of the platform |
|---|---|---|
| [list](list.gab) | `List[T]`, a growable array whose values may be linear, `List.collect` of a walk; like `Map` it takes another heap, `List[T, H]` | memory |
| [bytes](bytes.gab) | `Source` and `Target`: numbers in either byte order and parts, one behind the other, out of bytes and into them | nothing |
| [deque](deque.gab) | `Deque[T]`, a row that grows and shrinks at both ends | memory |
| [map](map.gab) | `Map[K, V]`, keys to values, with a bound for every search; a key that owns memory is found by what names it | memory |
| [ordered](ordered.gab) | `OrderedMap[K, V, F]`, entries in key order, balanced | memory |
| [sorted](sorted.gab) | `Sorted[K, V, N]`, at most `N` entries in key order, whose headers say what is held | nothing |
| [queue](queue.gab) | `Fifo` and `Shared`, messages between any number of contexts | nothing; to wait, a `sleep` |
| [ring](ring.gab) | `Sender[T, N]` and `Receiver[T, N]`, the two ends of a ring without locks | its memory, once |
| [schedulers](schedulers.gab) | `FairQueue` and `PriorityQueue`, the ready queues of a kernel | nothing |
| [short](short.gab) | `Short[N]`, a text of at most `N` bytes in place | nothing |
| [slabs](slabs.gab) | the heap behind `memory.allocate` | pages |
| [slots](slots.gab) | `Slots[T]`, objects found by a name that never meets another one | memory |
| [ranking](ranking.gab) | `Ranking[T, F]`, of which the first value is at hand | memory |
| [sort](sort.gab) | sorting in place, also within a bound of steps | nothing |
| [trees](trees.gab) | `Way[T]`, a walk through a tree in an arena that keeps its open work in memory and not on the stack | memory |
| [walks](walks.gab) | walks made of walks, for the head of a `for`: `xs.kept(test)` leaves out, `xs.turned(f)` changes, `parts` gives several at once | nothing |

A hosted system fills the modules that touch the outside: `std.files`, `std.sockets`, `std.local`, `std.rings`,
`std.ready`, `std.pipes` and `std.programs`.
Their text for Linux is the folder [linux](linux): [calls](linux/calls.gab) the calls of the system,
[files](linux/files.gab), [sockets](linux/sockets.gab), [local](linux/local.gab), which hands over open files,
[rings](linux/rings.gab), many operations for one call, [programs](linux/programs.gab), which starts other programs,
[pipes](linux/pipes.gab), which read from them and write to them,
and [ready](linux/ready.gab), which waits for all of them. They need `system: linux` and the
calls of the platform description ([SYNTAX.md](../dokumente/SYNTAX.md), section 12.5).

`std.text`, the texts of numbers and lines, stands in section 14.2 with its signatures.
