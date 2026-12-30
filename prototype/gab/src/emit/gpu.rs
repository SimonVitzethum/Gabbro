//! The host loader for PTX modules, over the driver API by dlopen. It creates a context
//! (cuInit, cuDeviceGet, cuDevicePrimaryCtxRetain, cuCtxSetCurrent), loads the module with
//! cuModuleLoadDataEx into an error log buffer, and launches one described kernel with
//! real arguments over device buffers (cuMemAlloc_v2, cuMemcpyHtoD_v2, cuLaunchKernel,
//! cuMemcpyDtoH_v2 back). Every CUDA call's error code is reported. The library path is
//! libcuda.so.1 unless GAB_CUDA_LIB names another (the fake library used in tests).
//!
//! One kernel per call: a faulting kernel spoils its context, so `gpu-tests` runs each
//! kernel in a process of its own (the `gpu-one` subcommand) and only this launch is
//! in the process that dies.
use std::ffi::{c_char, c_void, CString};
use std::path::Path;

type CuResult = i32;
type CuInit = unsafe extern "C" fn(u32) -> CuResult;
type CuDeviceGet = unsafe extern "C" fn(*mut i32, i32) -> CuResult;
type CuCtxRetain = unsafe extern "C" fn(*mut *mut c_void, i32) -> CuResult;
type CuCtxSetCurrent = unsafe extern "C" fn(*mut c_void) -> CuResult;
type CuModuleLoadEx = unsafe extern "C" fn(*mut *mut c_void, *const c_char, u32, *mut u32, *mut *mut c_void) -> CuResult;
type CuModuleGetFunction = unsafe extern "C" fn(*mut *mut c_void, *mut c_void, *const c_char) -> CuResult;
type CuMemAlloc = unsafe extern "C" fn(*mut u64, usize) -> CuResult;
type CuMemFree = unsafe extern "C" fn(u64) -> CuResult;
type CuMemcpyHtoD = unsafe extern "C" fn(u64, *const c_void, usize) -> CuResult;
type CuMemcpyDtoH = unsafe extern "C" fn(*mut c_void, u64, usize) -> CuResult;
type CuLaunchKernel = unsafe extern "C" fn(
    *mut c_void,
    u32,
    u32,
    u32,
    u32,
    u32,
    u32,
    u32,
    *mut c_void,
    *mut *mut c_void,
    *mut c_void,
) -> CuResult;
type CuCtxSynchronize = unsafe extern "C" fn() -> CuResult;
type CuModuleGetGlobal = unsafe extern "C" fn(*mut u64, *mut c_void, *const c_char) -> CuResult;

#[allow(non_camel_case_types)]
type dlopen_fn = unsafe extern "C" fn(*const c_char, i32) -> *mut c_void;
#[allow(non_camel_case_types)]
type dlsym_fn = unsafe extern "C" fn(*mut c_void, *const c_char) -> *mut c_void;

extern "C" {
    fn dlopen(filename: *const c_char, flag: i32) -> *mut c_void;
    fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
}

fn sym<T>(h: *mut c_void, name: &str) -> Result<T, String> {
    let cname = CString::new(name).map_err(|_| format!("bad symbol name {name}"))?;
    let p = unsafe { dlsym(h, cname.as_ptr()) };
    if p.is_null() {
        return Err(format!("libcuda has no {name}"));
    }
    Ok(unsafe { std::mem::transmute_copy(&p) })
}

fn check(call: &str, rc: CuResult) -> Result<(), String> {
    if rc != 0 {
        return Err(format!("{call} failed: CUDA error {rc}"));
    }
    Ok(())
}

/// One kernel parameter of one test case, with its seeded initial bytes.
#[derive(Clone, Debug)]
pub enum ParamKind {
    /// A by-value scalar of exactly these bytes.
    Scalar { bytes: Vec<u8> },
    /// Storage of exactly these bytes, passed by pointer (a fixed array, a record).
    Fixed { init: Vec<u8> },
    /// A slice: device pointer plus length, `init` holding `len` elements.
    Slice { elem_bytes: usize, len: u64, float: bool, init: Vec<u8> },
    /// A view: a `{ptr, extents}` cell in device memory over `init` bytes of data.
    View { elem_bytes: usize, extents: Vec<u64>, float: bool, init: Vec<u8> },
    /// An offsets table: a `{ptr, blocks}` cell over `blocks` u32 of data.
    Offsets { blocks: u64, init: Vec<u8> },
    /// An appender: a `{buf, -, len=0, cap}` cell over `cap` elements.
    Appender { elem_bytes: usize, cap: u64, float: bool, init: Vec<u8> },
}

impl ParamKind {
    /// Bytes this parameter contributes to the result concatenation (0 for scalars).
    pub fn segment_len(&self) -> usize {
        match self {
            ParamKind::Scalar { .. } => 0,
            ParamKind::Fixed { init } => init.len(),
            ParamKind::Slice { init, .. } => init.len(),
            ParamKind::View { init, .. } => init.len(),
            ParamKind::Offsets { init, .. } => init.len(),
            ParamKind::Appender { init, .. } => init.len(),
        }
    }
    pub fn initial_bytes(&self) -> &[u8] {
        match self {
            ParamKind::Scalar { .. } => &[],
            ParamKind::Fixed { init } => init,
            ParamKind::Slice { init, .. } => init,
            ParamKind::View { init, .. } => init,
            ParamKind::Offsets { init, .. } => init,
            ParamKind::Appender { init, .. } => init,
        }
    }
    pub fn float_elem_bytes(&self) -> Option<usize> {
        match self {
            ParamKind::Slice { elem_bytes, float, .. } if *float => Some(*elem_bytes),
            ParamKind::View { elem_bytes, float, .. } if *float => Some(*elem_bytes),
            ParamKind::Appender { elem_bytes, float, .. } if *float => Some(*elem_bytes),
            _ => None,
        }
    }
    pub fn is_appender(&self) -> bool {
        matches!(self, ParamKind::Appender { .. })
    }
    pub fn elem_bytes(&self) -> usize {
        match self {
            ParamKind::Scalar { .. } => 0,
            ParamKind::Fixed { .. } => 1,
            ParamKind::Slice { elem_bytes, .. } => *elem_bytes,
            ParamKind::View { elem_bytes, .. } => *elem_bytes,
            ParamKind::Offsets { .. } => 4,
            ParamKind::Appender { elem_bytes, .. } => *elem_bytes,
        }
    }
}

#[derive(Clone, Debug)]
pub struct KernelDesc {
    pub name: String,
    pub params: Vec<ParamKind>,
    pub grid: (u64, u64, u64),
    pub block: (u64, u64, u64),
}

impl KernelDesc {
    /// The initial contents of every buffer, concatenated in parameter order.
    pub fn initial_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        for p in &self.params {
            out.extend_from_slice(p.initial_bytes());
        }
        out
    }
    pub fn total_bytes(&self) -> usize {
        self.params.iter().map(|p| p.segment_len()).sum()
    }
}

fn kernel_entry_names(ptx_text: &str) -> Vec<String> {
    let mut out = vec![];
    for line in ptx_text.lines() {
        let t = line.trim_start();
        if let Some(rest) = t.strip_prefix(".visible .entry ").or_else(|| t.strip_prefix(".entry ")) {
            let name: String = rest.chars().take_while(|c| !c.is_whitespace() && *c != '(').collect();
            if !name.is_empty() {
                out.push(name);
            }
        }
    }
    out
}

/// Load the module at `ptx` and launch `desc` once, returning its buffers after the run.
pub fn launch_one(ptx: &Path, desc: &KernelDesc) -> Result<Vec<u8>, String> {
    let libname = std::env::var("GAB_CUDA_LIB").unwrap_or_else(|_| "libcuda.so.1".to_string());
    let clib = CString::new(libname.as_str()).map_err(|_| "bad library name".to_string())?;
    let h = unsafe { dlopen(clib.as_ptr(), 1 /* RTLD_LAZY */) };
    if h.is_null() {
        return Err(format!(
            "no GPU here: {libname} not loaded (the loader is built; {} was emitted and accepted by llc)",
            ptx.display()
        ));
    }
    unsafe {
        let cu_init: CuInit = sym(h, "cuInit")?;
        check("cuInit", cu_init(0))?;
        let cu_device_get: CuDeviceGet = sym(h, "cuDeviceGet")?;
        let mut device: i32 = 0;
        check("cuDeviceGet", cu_device_get(&mut device, 0))?;
        let cu_ctx_retain: CuCtxRetain = sym(h, "cuDevicePrimaryCtxRetain")?;
        let mut ctx: *mut c_void = std::ptr::null_mut();
        check("cuDevicePrimaryCtxRetain", cu_ctx_retain(&mut ctx, device))?;
        let cu_ctx_set: CuCtxSetCurrent = sym(h, "cuCtxSetCurrent")?;
        check("cuCtxSetCurrent", cu_ctx_set(ctx))?;

        let text = std::fs::read(ptx).map_err(|e| format!("{}: {e}", ptx.display()))?;
        let mut entries = kernel_entry_names(&String::from_utf8_lossy(&text));
        let head_text = String::from_utf8_lossy(&text).into_owned();
        // A finished image instead of PTX: the driver finds its kernels.
        let image = match std::env::var("GAB_CUBIN") { Ok(p) => Some(std::fs::read(&p).map_err(|e| format!("{p}: {e}"))?), Err(_) if text.starts_with(b"\x7fELF") => Some(text.clone()), _ => None };
        if image.is_some() { entries = vec![desc.name.clone()]; }
        let ctext = match image { Some(mut b) => { b.push(0); b } None => CString::new(text).map_err(|_| "PTX is not text".to_string())?.into_bytes_with_nul() };
        let load_ex: CuModuleLoadEx = sym(h, "cuModuleLoadDataEx")?;
        // cuda.h, CUjit_option: CU_JIT_ERROR_LOG_BUFFER = 5, CU_JIT_ERROR_LOG_BUFFER_SIZE_BYTES = 6; the size is the value itself.
        let mut errbuf = vec![0u8; 8192];
        let mut options: [u32; 2] = [5, 6];
        let mut values: [*mut c_void; 2] = [errbuf.as_mut_ptr() as *mut c_void, errbuf.len() as *mut c_void];
        let mut module: *mut c_void = std::ptr::null_mut();
        let rc = load_ex(&mut module, ctext.as_ptr() as *const _, 2, options.as_mut_ptr(), values.as_mut_ptr());
        if rc != 0 {
            let log = String::from_utf8_lossy(&errbuf).trim_matches(char::from(0)).to_string();
            return Err(format!("cuModuleLoadDataEx failed: CUDA error {rc}: {log}"));
        }
        if !entries.iter().any(|n| n == &desc.name) {
            return Err(format!("kernel {} not an entry of the module (entries: {})", desc.name, entries.join(", ")));
        }
        let get_fn: CuModuleGetFunction = sym(h, "cuModuleGetFunction")?;
        let mem_alloc: CuMemAlloc = sym(h, "cuMemAlloc_v2")?;
        let mem_free: CuMemFree = sym(h, "cuMemFree_v2")?;
        let htod: CuMemcpyHtoD = sym(h, "cuMemcpyHtoD_v2")?;
        let dtoh: CuMemcpyDtoH = sym(h, "cuMemcpyDtoH_v2")?;
        let launch: CuLaunchKernel = sym(h, "cuLaunchKernel")?;
        let sync: CuCtxSynchronize = sym(h, "cuCtxSynchronize")?;

        let ck = CString::new(desc.name.clone()).map_err(|_| "bad kernel name".to_string())?;
        let mut func: *mut c_void = std::ptr::null_mut();
        check("cuModuleGetFunction", get_fn(&mut func, module, ck.as_ptr()))?;

        // Device allocations, in creation order (cells for views/offsets/appenders
        // point at their data allocations).
        let mut allocs: Vec<u64> = vec![];
        let alloc = |bytes: usize, allocs: &mut Vec<u64>| -> Result<u64, String> {
            let mut dev = 0u64;
            check("cuMemAlloc_v2", mem_alloc(&mut dev, bytes.max(1)))?;
            allocs.push(dev);
            Ok(dev)
        };
        let mut copy_back: Vec<(u64, usize)> = vec![]; // (device ptr, length) in result order
        let mut scalar_storage: Vec<Vec<u8>> = vec![];
        // Arguments reference allocations by index; the pointer array is built after
        // every allocation, so Vec growth cannot move what it points at.
        enum ArgRef {
            Dev(usize),
            Scalar(usize),
        }
        let mut argrefs: Vec<ArgRef> = vec![];
        for p in &desc.params {
            match p {
                ParamKind::Scalar { bytes } => {
                    let mut storage = bytes.clone();
                    if storage.is_empty() {
                        storage.push(0);
                    }
                    scalar_storage.push(storage);
                    let idx = scalar_storage.len() - 1;
                    argrefs.push(ArgRef::Scalar(idx));
                }
                ParamKind::Fixed { init } => {
                    let dev = alloc(init.len(), &mut allocs)?;
                    if !init.is_empty() {
                        check("cuMemcpyHtoD_v2", htod(dev, init.as_ptr() as *const c_void, init.len()))?;
                    }
                    copy_back.push((dev, init.len()));
                    argrefs.push(ArgRef::Dev(allocs.len() - 1));
                }
                ParamKind::Slice { len, init, .. } => {
                    let dev = alloc(init.len(), &mut allocs)?;
                    if !init.is_empty() {
                        check("cuMemcpyHtoD_v2", htod(dev, init.as_ptr() as *const c_void, init.len()))?;
                    }
                    copy_back.push((dev, init.len()));
                    scalar_storage.push(len.to_le_bytes().to_vec());
                    argrefs.push(ArgRef::Dev(allocs.len() - 1));
                    let idx = scalar_storage.len() - 1;
                    argrefs.push(ArgRef::Scalar(idx));
                }
                ParamKind::View { extents, init, .. } => {
                    let dev = alloc(init.len(), &mut allocs)?;
                    if !init.is_empty() {
                        check("cuMemcpyHtoD_v2", htod(dev, init.as_ptr() as *const c_void, init.len()))?;
                    }
                    copy_back.push((dev, init.len()));
                    let mut cell = dev.to_le_bytes().to_vec();
                    for e in extents {
                        cell.extend_from_slice(&e.to_le_bytes());
                    }
                    let mut strides = vec![1u64; extents.len()];
                    let mut s = 1u64;
                    for i in (0..extents.len()).rev() {
                        strides[i] = s;
                        s *= extents[i];
                    }
                    for sv in &strides {
                        cell.extend_from_slice(&sv.to_le_bytes());
                    }
                    let cdev = alloc(cell.len(), &mut allocs)?;
                    check("cuMemcpyHtoD_v2", htod(cdev, cell.as_ptr() as *const c_void, cell.len()))?;
                    argrefs.push(ArgRef::Dev(allocs.len() - 1));
                }
                ParamKind::Offsets { blocks, init } => {
                    let dev = alloc(init.len(), &mut allocs)?;
                    if !init.is_empty() {
                        check("cuMemcpyHtoD_v2", htod(dev, init.as_ptr() as *const c_void, init.len()))?;
                    }
                    copy_back.push((dev, init.len()));
                    let mut cell = dev.to_le_bytes().to_vec();
                    cell.extend_from_slice(&blocks.to_le_bytes());
                    let cdev = alloc(cell.len(), &mut allocs)?;
                    check("cuMemcpyHtoD_v2", htod(cdev, cell.as_ptr() as *const c_void, cell.len()))?;
                    argrefs.push(ArgRef::Dev(allocs.len() - 1));
                }
                ParamKind::Appender { cap, init, .. } => {
                    let dev = alloc(init.len(), &mut allocs)?;
                    if !init.is_empty() {
                        check("cuMemcpyHtoD_v2", htod(dev, init.as_ptr() as *const c_void, init.len()))?;
                    }
                    copy_back.push((dev, init.len()));
                    let mut cell = dev.to_le_bytes().to_vec();
                    cell.extend_from_slice(&0u64.to_le_bytes()); // second field, unused by reserve
                    cell.extend_from_slice(&0u64.to_le_bytes()); // len
                    cell.extend_from_slice(&cap.to_le_bytes()); // cap
                    let cdev = alloc(cell.len(), &mut allocs)?;
                    check("cuMemcpyHtoD_v2", htod(cdev, cell.as_ptr() as *const c_void, cell.len()))?;
                    argrefs.push(ArgRef::Dev(allocs.len() - 1));
                }
            }
        }
        let mut final_args: Vec<*mut c_void> = argrefs
            .iter()
            .map(|a| match a {
                ArgRef::Dev(i) => &mut allocs[*i] as *mut u64 as *mut c_void,
                ArgRef::Scalar(i) => scalar_storage[*i].as_mut_ptr() as *mut c_void,
            })
            .collect();
        let (gx, gy, gz) = (desc.grid.0.max(1) as u32, desc.grid.1.max(1) as u32, desc.grid.2.max(1) as u32);
        let (bx, by, bz) = (desc.block.0.max(1) as u32, desc.block.1.max(1) as u32, desc.block.2.max(1) as u32);
        // On a failed launch or sync, read the trap word back: the kernel stores
        // the line of the failing check there before trapping (see emit::cx).
        let trap_word = |module: *mut c_void| -> Option<i64> {
            let get_global: CuModuleGetGlobal = sym(h, "cuModuleGetGlobalByName").ok()?;
            let name = CString::new("gab_trap_word").ok()?;
            let mut dev = 0u64;
            if get_global(&mut dev, module, name.as_ptr()) != 0 || dev == 0 {
                return None;
            }
            let mut word: i64 = 0;
            if dtoh(&mut word as *mut i64 as *mut c_void, dev, 8) != 0 {
                return None;
            }
            Some(word)
        };
        // Grid chains (scan, ordered reserve) start their turn counters at
        // zero for every launch, whatever launch ran before them in this
        // module; the emitter lists their globals at the head of the PTX.
        // A kernel that waits for the whole grid (`grid.barrier`) is refused
        // here where more groups are launched than the card can hold at
        // once, instead of spinning for groups that never start.
        {
            let head = &head_text;
            let needs_barrier = head.lines().any(|l| l.contains("grid_barrier=1") && l.contains(&format!("entry={}", desc.name)));
            if needs_barrier {
                type CuOccupancy = unsafe extern "C" fn(*mut i32, *mut c_void, i32, usize) -> i32;
                type CuDeviceGetAttribute = unsafe extern "C" fn(*mut i32, i32, i32) -> i32;
                let occ: Option<CuOccupancy> = sym(h, "cuOccupancyMaxActiveBlocksPerMultiprocessor").ok();
                let attr: Option<CuDeviceGetAttribute> = sym(h, "cuDeviceGetAttribute").ok();
                if let (Some(occ), Some(attr)) = (occ, attr) {
                    let mut per_sm: i32 = 0;
                    let mut sms: i32 = 0;
                    let block_threads = (bx as i32).saturating_mul(by as i32).saturating_mul(bz as i32);
                    let _ = occ(&mut per_sm, func, block_threads, 0);
                    // CU_DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT
                    let _ = attr(&mut sms, 16, device);
                    let capacity = (per_sm.max(0) as u64).saturating_mul(sms.max(0) as u64);
                    let groups = (gx as u64).saturating_mul(gy as u64).saturating_mul(gz as u64);
                    if per_sm > 0 && sms > 0 && groups > capacity {
                        return Err(format!(
                            "Unsupported: grid.barrier needs all {groups} groups resident, the card holds {capacity}"
                        ));
                    }
                }
            }
            for line in head.lines() {
                let Some(rest) = line.trim_start().strip_prefix("// gab-chain ") else { continue };
                let (mut gname, mut gsize, mut ginit) = (String::new(), 0usize, String::new());
                for tok in rest.split_whitespace() {
                    if let Some(v) = tok.strip_prefix("name=") { gname = v.to_string(); }
                    if let Some(v) = tok.strip_prefix("size=") { gsize = v.parse().unwrap_or(0); }
                    if let Some(v) = tok.strip_prefix("init=") { ginit = v.to_string(); }
                }
                if gname.is_empty() || gsize == 0 { continue; }
                let mut init = vec![0u8; gsize];
                for i in (0..ginit.len().min(gsize * 2)).step_by(2) {
                    if let Ok(b) = u8::from_str_radix(&ginit[i..i + 2], 16) {
                        init[i / 2] = b;
                    }
                }
                type CuModuleGetGlobal2 = unsafe extern "C" fn(*mut u64, *mut c_void, *const c_char) -> i32;
                let get_global: Option<CuModuleGetGlobal2> = sym(h, "cuModuleGetGlobalByName").ok();
                if let Some(get_global) = get_global {
                    if let Ok(cname) = CString::new(gname) {
                        let mut dev = 0u64;
                        if get_global(&mut dev, module, cname.as_ptr()) == 0 && dev != 0 {
                            let _ = htod(dev, init.as_ptr() as *const c_void, init.len());
                        }
                    }
                }
            }
        }
        let rc = launch(func, gx, gy, gz, bx, by, bz, 0, std::ptr::null_mut(), final_args.as_mut_ptr(), std::ptr::null_mut());
        if rc != 0 {
            return Err(match trap_word(module) {
                Some(w) if w >= 0 => format!("cuLaunchKernel failed: CUDA error {rc} (trap at line {w})"),
                Some(_) => format!("cuLaunchKernel failed: CUDA error {rc} (trap)"),
                None => format!("cuLaunchKernel failed: CUDA error {rc}"),
            });
        }
        let src = sync();
        if src != 0 {
            return Err(match trap_word(module) {
                Some(w) if w >= 0 => format!("cuCtxSynchronize failed: CUDA error {src} (trap at line {w})"),
                Some(_) => format!("cuCtxSynchronize failed: CUDA error {src} (trap)"),
                None => format!("cuCtxSynchronize failed: CUDA error {src}"),
            });
        }
        let mut out: Vec<u8> = Vec::new();
        for (dev, len) in &copy_back {
            let start = out.len();
            out.resize(start + len, 0);
            if *len > 0 {
                check("cuMemcpyDtoH_v2", dtoh(out.as_mut_ptr().add(start) as *mut c_void, *dev, *len))?;
            }
        }
        for dev in &allocs {
            check("cuMemFree_v2", mem_free(*dev))?;
        }
        Ok(out)
    }
}

// ---- The spec file handed to a `gpu-one` process ----------------------------------

fn w_u64(out: &mut Vec<u8>, v: u64) {
    out.extend_from_slice(&v.to_le_bytes());
}
fn w_u32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}
fn w_bytes(out: &mut Vec<u8>, b: &[u8]) {
    w_u32(out, b.len() as u32);
    out.extend_from_slice(b);
}

struct Reader<'a> {
    b: &'a [u8],
    at: usize,
}
impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        let end = self.at.checked_add(n).ok_or("spec overflow")?;
        if end > self.b.len() {
            return Err("spec truncated".to_string());
        }
        let s = &self.b[self.at..end];
        self.at = end;
        Ok(s)
    }
    fn u64(&mut self) -> Result<u64, String> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }
    fn u32(&mut self) -> Result<u32, String> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }
    fn u8(&mut self) -> Result<u8, String> {
        Ok(self.take(1)?[0])
    }
    fn bytes(&mut self) -> Result<Vec<u8>, String> {
        let n = self.u32()? as usize;
        Ok(self.take(n)?.to_vec())
    }
}

/// Serialize one launch: PTX path, kernel name, grid/block, parameters with bytes.
pub fn save_spec(path: &Path, ptx: &Path, desc: &KernelDesc) -> Result<(), String> {
    let mut out: Vec<u8> = Vec::new();
    out.extend_from_slice(b"GK1\0");
    w_bytes(&mut out, ptx.to_string_lossy().as_bytes());
    w_bytes(&mut out, desc.name.as_bytes());
    for v in [desc.grid.0, desc.grid.1, desc.grid.2, desc.block.0, desc.block.1, desc.block.2] {
        w_u64(&mut out, v);
    }
    w_u32(&mut out, desc.params.len() as u32);
    for p in &desc.params {
        match p {
            ParamKind::Scalar { bytes } => {
                out.push(0);
                w_bytes(&mut out, bytes);
            }
            ParamKind::Fixed { init } => {
                out.push(1);
                w_bytes(&mut out, init);
            }
            ParamKind::Slice { elem_bytes, len, float, init } => {
                out.push(2);
                w_u64(&mut out, *elem_bytes as u64);
                w_u64(&mut out, *len);
                out.push(if *float { 1 } else { 0 });
                w_bytes(&mut out, init);
            }
            ParamKind::View { elem_bytes, extents, float, init } => {
                out.push(3);
                w_u64(&mut out, *elem_bytes as u64);
                w_u32(&mut out, extents.len() as u32);
                for e in extents {
                    w_u64(&mut out, *e);
                }
                out.push(if *float { 1 } else { 0 });
                w_bytes(&mut out, init);
            }
            ParamKind::Offsets { blocks, init } => {
                out.push(4);
                w_u64(&mut out, *blocks);
                w_bytes(&mut out, init);
            }
            ParamKind::Appender { elem_bytes, cap, float, init } => {
                out.push(5);
                w_u64(&mut out, *elem_bytes as u64);
                w_u64(&mut out, *cap);
                out.push(if *float { 1 } else { 0 });
                w_bytes(&mut out, init);
            }
        }
    }
    std::fs::write(path, out).map_err(|e| format!("{}: {e}", path.display()))
}

pub fn load_spec(path: &Path) -> Result<(std::path::PathBuf, KernelDesc), String> {
    let data = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut r = Reader { b: &data, at: 0 };
    if r.take(4)? != b"GK1\0" {
        return Err("bad spec magic".to_string());
    }
    let ptx = std::path::PathBuf::from(String::from_utf8_lossy(&r.bytes()?).into_owned());
    let name = String::from_utf8_lossy(&r.bytes()?).into_owned();
    let mut dims = [0u64; 6];
    for d in &mut dims {
        *d = r.u64()?;
    }
    let n = r.u32()?;
    let mut params = vec![];
    for _ in 0..n {
        let tag = r.u8()?;
        let p = match tag {
            0 => ParamKind::Scalar { bytes: r.bytes()? },
            1 => ParamKind::Fixed { init: r.bytes()? },
            2 => {
                let elem_bytes = r.u64()? as usize;
                let len = r.u64()?;
                let float = r.u8()? != 0;
                let init = r.bytes()?;
                ParamKind::Slice { elem_bytes, len, float, init }
            }
            3 => {
                let elem_bytes = r.u64()? as usize;
                let rank = r.u32()? as usize;
                let mut extents = vec![];
                for _ in 0..rank {
                    extents.push(r.u64()?);
                }
                let float = r.u8()? != 0;
                let init = r.bytes()?;
                ParamKind::View { elem_bytes, extents, float, init }
            }
            4 => {
                let blocks = r.u64()?;
                let init = r.bytes()?;
                ParamKind::Offsets { blocks, init }
            }
            5 => {
                let elem_bytes = r.u64()? as usize;
                let cap = r.u64()?;
                let float = r.u8()? != 0;
                let init = r.bytes()?;
                ParamKind::Appender { elem_bytes, cap, float, init }
            }
            _ => return Err(format!("bad spec param tag {tag}")),
        };
        params.push(p);
    }
    Ok((
        ptx,
        KernelDesc { name, params, grid: (dims[0], dims[1], dims[2]), block: (dims[3], dims[4], dims[5]) },
    ))
}

#[allow(dead_code)]
fn _unused(_: dlopen_fn, _: dlsym_fn) {}
