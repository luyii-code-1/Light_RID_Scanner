"""Station UI template reuse for the viewer live/history pages."""

from __future__ import annotations

import ast
from html import escape

from viewer.paths import APP_VERSION, ASSETS_DIR, STATION_WEB_SERVER
from viewer.ui_common import station_page


_CACHE: dict[str, str] | None = None


def build_viewer_login_page(password_enabled: bool, sso_enabled: bool, next_path: str) -> str:
    form = ""
    if password_enabled:
        form = f"""
<form id="login-form" method="post" action="/api/login" data-next="{escape(next_path, quote=True)}">
  <div class="field"><label for="username">用户名</label>
    <input id="username" name="username" autocomplete="username" required autofocus></div>
  <div class="field"><label for="password">密码</label>
    <input id="password" name="password" type="password" autocomplete="current-password" required></div>
  <button class="btn primary" type="submit">登录</button>
  <div role="status" id="login-status"></div>
</form>"""
    message = ""
    if sso_enabled:
        message = "<p>单点登录请使用管理员提供的 SSO 链接。</p>"
    elif not password_enabled:
        message = "<p>请联系管理员配置登录方式。</p>"
    body = f'<main class="card login"><h1>登录 Light RID Node Center</h1>{form}{message}</main>'
    script = """
const form = document.getElementById('login-form');
if(form) form.addEventListener('submit', async function(event){
  event.preventDefault();
  const button = form.querySelector('button');
  if(button.disabled) return;
  const status = document.getElementById('login-status');
  button.disabled = true;
  status.textContent = '正在登录…';
  try{
    const response = await fetch(form.action, {
      method:'POST', headers:{'Content-Type':'application/json'},
      body:JSON.stringify(Object.fromEntries(new FormData(form)))
    });
    const data = await response.json();
    if(!response.ok || !data.ok) throw new Error(data.error || '登录失败');
    location.replace(form.dataset.next || '/');
  }catch(error){
    status.textContent = error.message || '登录失败';
    button.disabled = false;
  }
});
"""
    css = """
.wrap{max-width:440px;margin:auto;min-height:100dvh;display:grid;align-items:center}
.login h1{margin:0 0 20px;font-size:22px}
.login form{display:grid;gap:16px}
.login [role=status]:empty{display:none}
"""
    return station_page("登录", body, script, extra_css=css)


def _inject_html_once(html_src: str, marker: str, extra: str) -> str:
    if marker not in html_src:
        return html_src + extra
    return html_src.replace(marker, extra + marker, 1)

def _rid_home_asset_url() -> str:
    asset_url = "/assets/vue/rid-home.js"
    asset_path = ASSETS_DIR / "vue" / "rid-home.js"
    try:
        st = asset_path.stat()
        return f"{asset_url}?v={int(st.st_mtime)}-{int(st.st_size)}"
    except OSError:
        return asset_url


def _load_station_template_parts() -> dict[str, str]:
    global _CACHE
    if _CACHE is not None:
        return dict(_CACHE)
    if not STATION_WEB_SERVER.exists():
        raise FileNotFoundError(f"missing station web template: {STATION_WEB_SERVER}")
    tree = ast.parse(STATION_WEB_SERVER.read_text(encoding="utf-8"))
    wanted = {"_PAGE_HTML", "_MAIN_PAGE_PATCH_CSS", "_MAIN_PAGE_PATCH_JS"}
    found: dict[str, str] = {}
    for node in tree.body:
        if not isinstance(node, ast.Assign):
            continue
        for target in node.targets:
            if isinstance(target, ast.Name) and target.id in wanted:
                found[target.id] = str(ast.literal_eval(node.value))
    missing = wanted - set(found)
    if missing:
        raise RuntimeError("station template missing: " + ", ".join(sorted(missing)))
    _CACHE = dict(found)
    return found


def _viewer_patch_js() -> str:
    return r"""
(function(){
  var viewerDataLoaded = false;
  var viewerLoadingStartedAt = 0;
  var viewerLoadingTargetText = '远程节点';
  var viewerLoadingTimeoutSec = 15;
  function qs(id){ return document.getElementById(id); }
  function removeNode(node){ if(node && node.parentNode) node.parentNode.removeChild(node); }
  function removeId(id){ removeNode(qs(id)); }
  function escViewer(v){
    return String(v == null ? '' : v).replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;').replace(/"/g,'&quot;');
  }
  function removeClosestById(id, selector){
    var node = qs(id);
    if(node && node.closest) removeNode(node.closest(selector));
  }
  function stripDetailReparseUi(){
    Array.prototype.slice.call(document.querySelectorAll('.detail-reparse-box')).forEach(removeNode);
  }
  function suppressStationSniffUi(){
    var badge = qs('sniff-state');
    if(badge){
      badge.classList.remove('warn','err');
      badge.classList.add('ok');
      badge.textContent = '聚合';
    }
    var stat = badge && badge.closest ? badge.closest('.stat') : null;
    if(stat && stat.firstChild) stat.firstChild.textContent = '节点 ';
    var banner = qs('sniff-banner');
    if(banner){
      banner.style.display = 'none';
      banner.textContent = '';
      banner.className = 'sniff-banner';
    }
    Array.prototype.slice.call(document.querySelectorAll('.banner')).forEach(function(node){
      var text = String(node.textContent || '');
      if(text.indexOf('采集告警') >= 0 || text.indexOf('采集异常') >= 0) removeNode(node);
    });
  }
  function sanitizeViewerMeta(meta){
    if(!meta || typeof meta !== 'object') return meta;
    var out = Object.assign({}, meta);
    out.sniff_state = 'ok';
    out.sniff_iface = 'node-center';
    if(out.viewer_loading){
      out.sniff_msg = '正在读取节点';
      out.sniff_last_pkt = '';
    }else if(!out.sniff_msg){
      out.sniff_msg = 'Viewer 聚合';
    }
    return out;
  }
  function patchTitle(){
    try{ document.title = 'Light RID Node Center'; }catch(_e){}
    var title = document.querySelector('header h1');
    if(title) title.textContent = 'Light RID Node Center';
    var ver = document.querySelector('.app-version-label');
    if(ver && ver.textContent.indexOf('viewer') < 0) ver.textContent = String(ver.textContent || '') + ' viewer';
  }
  function syncViewerBaseLabels(){
    var cards = qs('live-card-list');
    if(cards && cards.getAttribute('data-vue-mounted') === '1') return;
    var rows = Array.isArray(window.latestDroneRows) ? window.latestDroneRows : [];
    var bySn = {};
    rows.forEach(function(e){
      var sn = String((e && e.sn) || '');
      if(sn) bySn[sn] = e;
    });
    Array.prototype.slice.call(document.querySelectorAll('.live-card[data-sn]')).forEach(function(card){
      var sn = card.getAttribute('data-sn') || '';
      var e = bySn[sn] || {};
      var text = String(e.discovered_base_text || '');
      var old = card.querySelector('.viewer-base-label');
      if(!text){
        if(old && old.parentNode) old.parentNode.removeChild(old);
        return;
      }
      if(!old){
        old = document.createElement('div');
        old.className = 'viewer-base-label';
        var grid = card.querySelector('.live-card-grid');
        if(grid && grid.parentNode) grid.parentNode.insertBefore(old, grid);
        else card.appendChild(old);
      }
      old.textContent = text;
      old.title = text;
    });
  }
  function patchViewerFunctions(){
    if(typeof window.applySniffStatus === 'function' && !window.applySniffStatus.__viewerPatched){
      window.applySniffStatus = function(meta){
        var badge = qs('sniff-state');
        if(badge){
          badge.classList.remove('warn','err');
          badge.classList.add('ok');
          badge.textContent = (meta && meta.viewer_loading) ? '读取' : '聚合';
        }
        suppressStationSniffUi();
      };
      window.applySniffStatus.__viewerPatched = true;
    }
    if(typeof window.showBanner === 'function' && !window.showBanner.__viewerPatched){
      var oldBanner = window.showBanner;
      window.showBanner = function(text, kind, timeoutMs, opts){
        var value = String(text || '');
        if(value.indexOf('采集告警') >= 0 || value.indexOf('采集异常') >= 0) return null;
        return oldBanner(text, kind, timeoutMs, opts);
      };
      window.showBanner.__viewerPatched = true;
    }
    if(typeof window.detailReparseControls === 'function' && !window.detailReparseControls.__viewerDisabled){
      window.detailReparseControls = function(){ return ''; };
      window.detailReparseControls.__viewerDisabled = true;
    }
    if(typeof window.buildInfoHtml === 'function' && !window.buildInfoHtml.__viewerPatched){
      var oldInfo = window.buildInfoHtml;
      window.buildInfoHtml = function(e){
        var html = oldInfo(e);
        var text = String((e && e.discovered_base_text) || '');
        if(text && html.indexOf('发现的基站') < 0){
          html = html.replace('<div class="info-grid">', '<div class="info-grid"><div class="info-row"><span class="k">发现的基站：</span><span class="v">'+esc(text)+'</span></div>');
        }
        return html;
      };
      window.buildInfoHtml.__viewerPatched = true;
    }
    if(typeof window.renderLiveCards === 'function' && !window.renderLiveCards.__viewerPatched){
      var oldCards = window.renderLiveCards;
      window.renderLiveCards = function(list){
        oldCards(list);
        syncViewerBaseLabels();
      };
      window.renderLiveCards.__viewerPatched = true;
    }
    if(typeof window.onData === 'function' && !window.onData.__viewerLoadingPatched){
      var oldOnData = window.onData;
      window.onData = function(d){
        var isLoading = !!(d && d.meta && d.meta.viewer_loading);
        if(d && d.meta) d = Object.assign({}, d, {meta: sanitizeViewerMeta(d.meta)});
        if(isLoading){
          if(viewerDataLoaded){
            var status = qs('ws-status');
            if(status) status.textContent = '正在读取节点';
            return;
          }
          var targets = Array.isArray(d.meta.viewer_loading_targets) ? d.meta.viewer_loading_targets : [];
          if(targets.length){
            viewerLoadingTargetText = targets.slice(0, 4).join('、') + (targets.length > 4 ? ' 等' : '');
          }
          viewerLoadingTimeoutSec = Math.max(5, Number(d.meta.viewer_loading_timeout_sec || 15) || 15);
        }else{
          viewerDataLoaded = true;
          clearViewerLoadingState();
          if(typeof window.updateWsStatusLabel === 'function') window.updateWsStatusLabel();
        }
        oldOnData(d);
        setTimeout(tick, 0);
        if(isLoading) setViewerLoadingState();
      };
      window.onData.__viewerLoadingPatched = true;
    }
  }
  function loadingMessage(){
    if(!viewerLoadingStartedAt) viewerLoadingStartedAt = Date.now();
    var elapsed = Math.floor((Date.now() - viewerLoadingStartedAt) / 1000);
    var remain = Math.max(0, viewerLoadingTimeoutSec - elapsed);
    if(remain > 0){
      return '正在读取 ' + viewerLoadingTargetText + '…';
    }
    return '等待 ' + viewerLoadingTargetText + ' 响应…';
  }
  function loadingState(){
    if(!viewerLoadingStartedAt) viewerLoadingStartedAt = Date.now();
    var elapsed = Math.floor((Date.now() - viewerLoadingStartedAt) / 1000);
    var remain = Math.max(0, viewerLoadingTimeoutSec - elapsed);
    if(remain > 0){
      return {
        detail: '\u6b63\u5728\u4ece ' + viewerLoadingTargetText + ' \u8bfb\u53d6',
        status: '' + elapsed + 's'
      };
    }
    return {
      detail: '\u7b49\u5f85 ' + viewerLoadingTargetText + ' \u54cd\u5e94',
      status: '' + elapsed + 's'
    };
  }
  function ensureLoadingOverlay(state){
    var host = qs('rid-loading-overlay');
    if(!host){
      host = document.createElement('div');
      host.id = 'rid-loading-overlay';
      host.className = 'rid-loading-overlay';
      host.innerHTML = '<div class="rid-loading-shell"><div class="rid-loading-box"><div class="rid-loading-head"><div class="rid-loading-spinner"><div class="rid-loading-spinner-core"><div class="rid-loading-bars"><span></span><span></span><span></span><span></span><span></span></div></div></div><div class="rid-loading-copy-wrap"><div class="rid-loading-title">\u8bfb\u53d6\u4e2d</div><div class="rid-loading-copy"></div></div></div><div class="rid-loading-meta"><div class="rid-loading-meta-line"><span class="rid-loading-meta-label">\u76ee\u6807</span><span class="rid-loading-meta-value" data-role="target"></span></div><div class="rid-loading-meta-line"><span class="rid-loading-meta-label">\u72b6\u6001</span><span class="rid-loading-meta-value" data-role="status"></span></div></div></div></div>';
      document.body.appendChild(host);
    }
    var title = host.querySelector('.rid-loading-title');
    var copy = host.querySelector('.rid-loading-copy');
    if(copy) copy.textContent = state.detail;
    if(title) title.textContent = '\u8bfb\u53d6\u4e2d';
    var target = host.querySelector('[data-role="target"]');
    if(target) target.textContent = viewerLoadingTargetText;
    var status = host.querySelector('[data-role="status"]');
    if(status) status.textContent = state.status;
    host.classList.add('show');
    document.body.classList.add('rid-loading-active');
  }
  function clearViewerLoadingState(){
    var host = qs('rid-loading-overlay');
    if(host) host.classList.remove('show');
    document.body.classList.remove('rid-loading-active');
  }
  function setViewerLoadingState(){
    if(viewerDataLoaded) return;
    var msg = loadingState();
    ensureLoadingOverlay(msg);
    var count = qs('live-card-count');
    if(count) count.textContent = '-';
    var hint = qs('map-hint');
    if(hint) hint.textContent = msg.detail;
    var status = qs('ws-status');
    if(status) status.textContent = '读取中';
    var ts = qs('cur-ts');
    if(ts) ts.textContent = '读取中';
    if(status) status.textContent = '\u8bfb\u53d6\u4e2d';
    if(ts) ts.textContent = '\u8bfb\u53d6\u4e2d';
    var logbox = qs('logbox');
    if(logbox && !logbox.childElementCount){
      var line = document.createElement('div');
      line.className = 'ap';
      line.textContent = '[loading] ' + msg.detail;
      logbox.appendChild(line);
    }
  }
  function viewerMenuClass(anchor){
    var morePop = qs('main-more-pop');
    if(morePop && anchor && morePop.contains(anchor)) return 'btn-mini header-link-btn';
    return (anchor && anchor.className) || 'btn-mini header-link-btn';
  }
  function makeViewerMenuButton(id, text, href, anchor){
    var btn = qs(id);
    if(!btn){
      btn = document.createElement('button');
      btn.id = id;
      btn.type = 'button';
      if(anchor && anchor.parentNode) anchor.parentNode.insertBefore(btn, anchor.nextSibling);
    }
    btn.className = viewerMenuClass(anchor || btn);
    btn.textContent = text;
    if(btn.getAttribute('data-viewer-bound') !== '1'){
      btn.setAttribute('data-viewer-bound','1');
      btn.addEventListener('click', function(ev){
        ev.preventDefault();
        ev.stopPropagation();
        location.href = href;
      });
    }
    return btn;
  }
  function ensureThemeButton(anchor){
    anchor = anchor || qs('btn-viewer-nodes') || qs('btn-settings');
    if(anchor && !qs('btn-theme')){
      var theme = document.createElement('button');
      theme.id = 'btn-theme';
      theme.type = 'button';
      if(anchor.parentNode) anchor.parentNode.insertBefore(theme, anchor.nextSibling);
    }
    var btn = qs('btn-theme');
    if(btn){
      btn.className = viewerMenuClass(anchor || btn);
      btn.style.display = '';
      btn.textContent = document.body.classList.contains('theme-light') ? '深色' : '浅色';
      if(btn.getAttribute('data-viewer-theme-bound') !== '1'){
        btn.setAttribute('data-viewer-theme-bound','1');
        btn.addEventListener('click', function(ev){
          ev.preventDefault();
          ev.stopPropagation();
          if(typeof window.applyTheme === 'function'){
            window.applyTheme(document.body.classList.contains('theme-light') ? 'dark' : 'light');
          }
          setTimeout(ensureThemeButton, 0);
        });
      }
    }
  }
  function syncViewerMainMenu(){
    var morePop = qs('main-more-pop');
    ['btn-freeze','btn-web-notify','btn-clear-history','btn-adv-open','btn-hw-assistant','btn-logs','btn-diagnostic','adv-modal','notify-center-button','notify-center-panel'].forEach(removeId);
    removeClosestById('ap-list', '.panel');
    removeClosestById('ap-list-count', '.panel');
    removeClosestById('aplist', '.panel');
    var workflow = qs('main-workflow-wrap');
    if(workflow) workflow.style.display = 'none';
    stripDetailReparseUi();
    var settings = qs('btn-settings');
    if(settings && settings.getAttribute('data-viewer-bound') !== '1'){
      settings.setAttribute('data-viewer-bound','1');
      settings.textContent = '设置';
      settings.addEventListener('click', function(ev){ ev.preventDefault(); ev.stopPropagation(); location.href='/settings'; });
    }
    if(settings){
      settings.className = viewerMenuClass(settings);
      var nodes = makeViewerMenuButton('btn-viewer-nodes', '节点管理', '/nodes', settings);
      ensureThemeButton(nodes);
    }else if(morePop){
      var tail = morePop.lastElementChild;
      var fallback = makeViewerMenuButton('btn-viewer-nodes', '节点管理', '/nodes', tail);
      ensureThemeButton(fallback);
    }else{
      ensureThemeButton();
    }
  }
  function tick(){ patchTitle(); patchViewerFunctions(); syncViewerMainMenu(); syncViewerBaseLabels(); suppressStationSniffUi(); setViewerLoadingState(); }
  function scheduleTicks(){
    [0, 120, 360, 900, 1800].forEach(function(delay){
      setTimeout(tick, delay);
    });
  }
  scheduleTicks();
})();
"""


def build_station_viewer_page() -> str:
    parts = _load_station_template_parts()
    html_src = parts["_PAGE_HTML"]
    html_src = html_src.replace("<body>", '<body class="viewer-mode">', 1)
    html_src = html_src.replace("__APP_VERSION_LABEL__", "viewer " + APP_VERSION)
    html_src = html_src.replace("<title>Light RID Scanner</title>", "<title>Light RID Node Center</title>")
    html_src = html_src.replace("Light RID Scanner", "Light RID Node Center")
    viewer_css = """
.viewer-base-label{margin:8px 0 6px;padding:8px 10px;border:1px solid var(--border);border-radius:var(--radius);background:color-mix(in srgb,var(--blue) 8%,var(--panel2));color:var(--txt);font:600 12px/1.35 var(--font-ui);white-space:normal;word-break:break-word}
body.theme-light .viewer-base-label{background:color-mix(in srgb,var(--blue) 7%,var(--panel2))}
.viewer-mode .detail-reparse-box,.viewer-mode .info-actions,.viewer-mode .model-map-add{display:none !important}
.viewer-loading-state{color:var(--dim);font-weight:650}
.viewer-mode #btn-freeze,
.viewer-mode #btn-web-notify,
.viewer-mode #btn-clear-history,
.viewer-mode #btn-adv-open,
.viewer-mode #btn-hw-assistant,
.viewer-mode #btn-logs,
.viewer-mode #btn-diagnostic,
.viewer-mode #main-workflow-wrap,
.viewer-mode #sniff-banner,
.viewer-mode #notify-center-button,
.viewer-mode #notify-center-panel{display:none !important}
.banner-stack{top:74px;width:auto;max-width:calc(100vw - 28px);align-items:center}
.banner{width:min(420px,calc(100vw - 32px));min-height:78px;border-radius:var(--radius-lg)}
"""
    html_src = _inject_html_once(html_src, "</style>", parts["_MAIN_PAGE_PATCH_CSS"] + "\n" + viewer_css + "\n")
    html_src = _inject_html_once(
        html_src,
        "</body>",
        "<script>\n"
        + parts["_MAIN_PAGE_PATCH_JS"]
        + "\n"
        + _viewer_patch_js()
        + "\n</script>\n"
        + f'<script src="{_rid_home_asset_url()}"></script>\n',
    )
    return html_src
